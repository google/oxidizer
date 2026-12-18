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

"""Runs oxidizer over testdata/*.cc and checks generated Rust and verdicts.

For testdata/<name>.cc, <name>.rs.golden holds the generated Rust shadow module
and VERDICTS.golden lists every function with its verdict and diagnostic codes.
Any unknown verdict fails even under --rebaseline.
"""

import argparse
import concurrent.futures
import difflib
import json
import os
import shutil
import subprocess
import sys


def split_license_header(text):
  """Splits a leading Apache 2.0 comment block (`#` or `//`) from golden text
  so checked-in license headers do not cause false golden diffs."""
  lines = text.splitlines(True)
  if not lines or 'Copyright' not in lines[0]:
    return '', text
  prefix = '//' if lines[0].startswith('//') else '#' if lines[0].startswith('#') else ''
  if not prefix:
    return '', text
  end = 0
  saw_license = False
  for i, line in enumerate(lines):
    if line.startswith(prefix):
      if 'Apache License' in line or 'limitations under the License' in line:
        saw_license = True
      end = i + 1
    elif line.strip() == '' and saw_license:
      end = i + 1
      break
    else:
      break
  if not saw_license:
    return '', text
  return ''.join(lines[:end]), ''.join(lines[end:])


def compare(path, expected, rebaseline):
  try:
    with open(path, encoding='utf-8') as f:
      raw_actual = f.read()
  except FileNotFoundError:
    raw_actual = ''
  existing_header, actual = split_license_header(raw_actual)
  if rebaseline:
    with open(path, 'w', encoding='utf-8') as f:
      f.write(existing_header + expected)
    return ''
  name = os.path.basename(path)
  return ''.join(
    difflib.unified_diff(
      actual.splitlines(True),
      expected.splitlines(True),
      name,
      name + ' (generated)',
    )
  )


def run_case(oxidizer, rustc, work_dir, profile, clang_args, source):
  case = os.path.basename(source)
  stem = case[: -len('.cc')]
  case_work = os.path.join(work_dir, stem)
  os.makedirs(case_work, exist_ok=True)
  report_path = os.path.join(case_work, stem + '.json')
  rust_path = os.path.join(case_work, stem + '.rs')
  cmd = [
    os.path.abspath(oxidizer),
    source,
    '--report',
    report_path,
    '--rustc',
    os.path.abspath(rustc),
    '--work-dir',
    case_work,
    '--profile',
    profile,
    '--emit-rust',
    rust_path,
    '--',
  ] + clang_args
  res = subprocess.run(cmd, capture_output=True, text=True)
  return source, case, stem, res, report_path, rust_path


def main():
  parser = argparse.ArgumentParser()
  parser.add_argument('--oxidizer', required=True)
  parser.add_argument('--rustc', default=shutil.which('rustc') or 'rustc')
  parser.add_argument('--work-dir', required=True)
  parser.add_argument('--profile', default='chromium')
  parser.add_argument('--stamp')
  parser.add_argument('--rebaseline', action='store_true')
  parser.add_argument('sources', nargs='+', help='.cc files')
  argv = sys.argv[1:]
  clang_args = []
  if '--' in argv:
    split = argv.index('--')
    argv, clang_args = argv[:split], argv[split + 1 :]
  args = parser.parse_args(argv)
  if os.environ.get('OXID_REBASELINE') == '1':
    args.rebaseline = True
  sources = sorted(args.sources, key=os.path.basename)
  os.makedirs(args.work_dir, exist_ok=True)

  failures = []
  verdicts = []
  counts = {'oxidizable': 0, 'non_oxidizable': 0, 'unknown': 0}
  summary = []

  with concurrent.futures.ThreadPoolExecutor(
    max_workers=min(8, len(sources))
  ) as pool:
    runs = list(
      pool.map(
        lambda s: run_case(
          args.oxidizer, args.rustc, args.work_dir, args.profile, clang_args, s
        ),
        sources,
      )
    )

  for source, case, stem, res, report_path, rust_path in runs:
    if res.returncode != 0:
      failures.append(f'{case}: oxidizer exited {res.returncode}\n{res.stderr}')
      continue
    with open(report_path, encoding='utf-8') as f:
      report = json.load(f)
    if report['clang_errors']:
      failures.append(f"{case}: {report['clang_errors']}")
      continue
    for fn in report['functions']:
      verdict = fn['verdict']
      counts[verdict] += 1
      codes = sorted({d['code'] for d in fn.get('diagnostics', [])})
      suffix = f" ({','.join(codes)})" if codes else ''
      verdicts.append(f"{case}:{fn['line']} {fn['name']} {verdict}{suffix}")
      if verdict == 'unknown':
        failures.append(f"{case}: {fn['name']} is unknown: {fn['reason']}")
    summary.append(f"{case}: {report['timing_ms']}")

    golden_rs = os.path.join(
      os.path.dirname(os.path.abspath(source)), stem + '.rs.golden'
    )
    with open(rust_path, encoding='utf-8') as f:
      failures.append(compare(golden_rs, f.read(), args.rebaseline))

  total = sum(counts.values())
  header = (
    f"# {len(sources)} files, {total} functions: "
    f"{counts['oxidizable']} oxidizable, "
    f"{counts['non_oxidizable']} non_oxidizable, "
    f"{counts['unknown']} unknown\n"
  )
  verdicts_path = os.path.join(
    os.path.dirname(os.path.abspath(sources[0])), 'VERDICTS.golden'
  )
  failures.append(
    compare(
      verdicts_path, header + '\n'.join(verdicts) + '\n', args.rebaseline
    )
  )

  failures = [f for f in failures if f]
  if failures:
    print('\n'.join(failures), file=sys.stderr)
    print(
      'Run with --rebaseline to accept the generated output as golden.',
      file=sys.stderr,
    )
    return 1
  if args.stamp:
    with open(args.stamp, 'w', encoding='utf-8') as f:
      f.write('\n'.join(summary) + '\n')
  return 0


if __name__ == '__main__':
  sys.exit(main())
