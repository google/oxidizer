#!/usr/bin/env python3
# Copyright 2026 Google LLC
#
# Licensed under the Apache License, Version 2.0 (the "License");
# you may not use this file except in compliance with the License.
# You may obtain a copy of the License at
#
#     https://www.apache.org/licenses/LICENSE-2.0
#
# Unless required by applicable law or agreed to in writing, software
# distributed under the License is distributed on an "AS IS" BASIS,
# WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
# See the License for the specific language governing permissions and
# limitations under the License.

"""Audits built-in Chrome and Abseil contract rule coverage against real C++ TUs.

Invokes `oxidizer --audit-chrome-contracts` across one or more sources (or a
build directory's compile database via `--build-dir` / `--compdb`) and prints
matched vs. unmatched rules to catch upstream type/method signature drift.
"""

import argparse
import concurrent.futures
import json
import os
import subprocess
import sys
import tempfile

import scan as scan_lib


def audit_one(oxidizer, source, cwd, clang_flags, work_dir, idx):
  out_path = os.path.join(work_dir, f'audit_{idx}.json')
  cmd = [
    os.path.abspath(oxidizer),
    source,
    '--audit-chrome-contracts',
    out_path,
    '--',
  ] + clang_flags
  proc = subprocess.run(cmd, cwd=cwd, capture_output=True, text=True)
  if proc.returncode != 0:
    return source, None, f'exit {proc.returncode}: {proc.stderr.strip()}'
  with open(out_path, encoding='utf-8') as f:
    return source, json.load(f), None


def main():
  parser = argparse.ArgumentParser(description=__doc__)
  parser.add_argument(
    '--oxidizer',
    help='path to oxidizer binary (defaults to cargo target/release/oxidizer)',
  )
  parser.add_argument('--build-dir', help='build dir to sample TUs from')
  parser.add_argument('--src-root', help='source root (defaults to repo or enclosing Chromium src)')
  parser.add_argument('--compdb', help='explicit compile_commands.json path')
  parser.add_argument('--limit', type=int, default=64, help='max TUs from compdb')
  parser.add_argument('--jobs', type=int, default=min(16, os.cpu_count() or 4))
  parser.add_argument(
    '--fail-on-unmatched',
    action='store_true',
    help='exit non-zero if any built-in rule matched zero declarations',
  )
  parser.add_argument('sources', nargs='*', help='explicit source files to audit')

  argv = sys.argv[1:]
  extra_clang = []
  if '--' in argv:
    split = argv.index('--')
    argv, extra_clang = argv[:split], argv[split + 1 :]
  args = parser.parse_args(argv)

  oxidizer_bin = os.path.abspath(args.oxidizer) if args.oxidizer else scan_lib.default_oxidizer()
  if not os.path.exists(oxidizer_bin):
    sys.exit(f'{oxidizer_bin} not found; build with `cargo build --release` or pass --oxidizer')

  tasks = []
  if args.build_dir or args.compdb:
    compdb_path = os.path.abspath(args.compdb) if args.compdb else None
    build_dir = (
      os.path.abspath(args.build_dir)
      if args.build_dir
      else os.path.dirname(compdb_path)
    )
    src_root = os.path.abspath(args.src_root) if args.src_root else scan_lib.SRC
    rdir = scan_lib.resource_dir(src_root)
    db = scan_lib.compile_database(build_dir, compdb_path, src_root)
    for entry in db:
      if len(tasks) >= args.limit:
        break
      f_raw = entry['file']
      if f_raw.endswith(('.S', '.s', '.mod.c')):
        continue
      cwd = entry.get('directory') or build_dir
      src = os.path.normpath(os.path.join(cwd, f_raw))
      cmd = entry.get('arguments') if 'arguments' in entry else entry['command']
      flags = scan_lib.split_command(cmd, f_raw) + ['-resource-dir', rdir] + extra_clang
      tasks.append((src, cwd, flags))
  if args.sources:
    src_root = os.path.abspath(args.src_root) if args.src_root else scan_lib.SRC
    has_rdir = any(
      f == '-resource-dir' or f.startswith('-resource-dir=')
      for f in extra_clang
    )
    pos_flags = (
      extra_clang
      if has_rdir
      else ['-resource-dir', scan_lib.resource_dir(src_root)] + extra_clang
    )
    for src in args.sources:
      tasks.append((os.path.abspath(src), os.getcwd(), pos_flags))

  if not tasks:
    parser.error('Provide --build-dir, --compdb, or at least one source file')

  matched = set()
  all_rules = set()
  errors = []
  with tempfile.TemporaryDirectory(prefix='oxid-audit-') as work_dir:
    with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as pool:
      futs = [
        pool.submit(audit_one, oxidizer_bin, src, cwd, flags, work_dir, i)
        for i, (src, cwd, flags) in enumerate(tasks)
      ]
      for fut in concurrent.futures.as_completed(futs):
        src, data, err = fut.result()
        if err:
          errors.append(f'{src}: {err}')
          continue
        matched.update(data['matched_rules'])
        all_rules.update(data['matched_rules'])
        all_rules.update(data['unmatched_rules'])

  unmatched = sorted(all_rules - matched)
  print(
    f'Audited {len(tasks)} TUs ({len(errors)} errors): '
    f'{len(matched)}/{len(all_rules)} built-in contract rules matched'
  )
  for err in errors[:10]:
    print(f'ERROR: {err}', file=sys.stderr)
  for rule in unmatched:
    print(f'UNMATCHED: {rule}')
  if errors or (args.fail_on_unmatched and unmatched):
    return 1
  return 0


if __name__ == '__main__':
  sys.exit(main())
