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

"""Runs the oxidizable translator over every in-scope translation unit of a
build directory and writes one scan: per-TU reports and models, a verdict
per function, and a summary.

The compile database of the build directory is the source of truth for
which files exist and with which flags they compile. The translator sees
each file exactly as the compiler did. Translation units are cached by the
content of everything that decides a verdict: the translator binary, the
flags, the source, and every header the compile read (from the depfile the
compile wrote), so a second scan of an unchanged tree costs nothing but
hashing.

  scan.py --build-dir out/android_x64 --out /tmp/scans/1 [--build]

Outputs under --out:
  reports/<path>.json   the translator's report per TU
  models/<path>.rs      the shadow model per TU
  verdicts.jsonl        one line per function: path, usr, name, line,
                        verdict, codes, cpp_line, reason
  VERDICTS.txt          the same, one readable line per function
  summary.json          counts, unknown reasons, timings, identity of the
                        scan (revision, translator, scope, compile database)
"""

import argparse
import concurrent.futures
import fnmatch
import glob
import hashlib
import json
import os
import shlex
import shutil
import subprocess
import sys
import tempfile
import time

_SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
_REPO_ROOT = os.path.dirname(_SCRIPT_DIR)
_FOUR_UP = os.path.dirname(os.path.dirname(_REPO_ROOT))
SRC = (
  _FOUR_UP
  if os.path.exists(os.path.join(_FOUR_UP, 'DEPS'))
  and os.path.exists(os.path.join(_FOUR_UP, 'third_party'))
  else _REPO_ROOT
)
DEFAULT_SCOPE = os.path.join(_SCRIPT_DIR, 'scope.txt')
OXIDIZER_NINJA_TARGET = 'clang_x64/oxidizer'
# Flags whose value is a path into the build directory and nothing else; they
# do not decide a verdict and would defeat the cache across build dirs.
NON_SEMANTIC_FLAGS_WITH_VALUE = ('-o', '-MF', '-MT', '-MQ')


_SHA256_CACHE = {}


def sha256_file(path):
  digest = _SHA256_CACHE.get(path)
  if digest is not None:
    return digest
  h = hashlib.sha256()
  with open(path, 'rb') as f:
    for chunk in iter(lambda: f.read(1 << 20), b''):
      h.update(chunk)
  digest = h.hexdigest()
  _SHA256_CACHE[path] = digest
  return digest


def read_scope(path):
  rules = []
  with open(path, encoding='utf-8') as f:
    for line in f:
      line = line.strip()
      if not line or line.startswith('#'):
        continue
      rules.append((line[0] == '+', line[1:]))
  return rules


def in_scope(rules, src_relative_path):
  included = False
  for include, pattern in rules:
    if fnmatch.fnmatchcase(src_relative_path, pattern):
      included = include
  return included


def find_ninja(src_root=SRC):
  cand = os.path.join(src_root, 'third_party', 'ninja', 'ninja')
  if os.path.exists(cand):
    return cand
  return shutil.which('ninja') or 'ninja'


def compile_database(build_dir, compdb_path=None, src_root=SRC):
  if compdb_path:
    with open(compdb_path, encoding='utf-8') as f:
      return json.load(f)
  compdb_in_build = os.path.join(build_dir, 'compile_commands.json')
  if os.path.exists(compdb_in_build):
    with open(compdb_in_build, encoding='utf-8') as f:
      return json.load(f)
  ninja = find_ninja(src_root)
  out = subprocess.check_output(
    [ninja, '-C', build_dir, '-t', 'compdb', '-x', 'cxx'],
    stderr=subprocess.DEVNULL,
  )
  return json.loads(out)


def src_relative(base_dir, file_in_command, src_root=SRC):
  """`../../components/x.cc` as seen from the build directory, as `components/x.cc`."""
  absolute = os.path.normpath(os.path.join(base_dir, file_in_command))
  return os.path.relpath(absolute, src_root)


def split_command(command, file_in_command=''):
  """The compiler flags of a compile database entry: no compiler, no source,
  no output or depfile paths."""
  argv = shlex.split(command)
  flags = []
  i = 1  # argv[0] is the compiler.
  while i < len(argv):
    a = argv[i]
    if a in NON_SEMANTIC_FLAGS_WITH_VALUE:
      i += 2
      continue
    if a == '-c':
      if i + 1 < len(argv) and not argv[i + 1].startswith('-'):
        i += 2  # `-c source`
      else:
        i += 1
      continue
    if a == file_in_command or (
      not a.startswith('-')
      and a.endswith(('.c', '.cc', '.cpp', '.cxx', '.mm', '.S', '.s'))
    ):
      i += 1
      continue
    flags.append(a)
    i += 1
  return flags


def recorded_deps(build_dir, outputs, src_root=SRC):
  """The files each compile read, as the build tool recorded them after
  consuming the compiler's depfile: `ninja -t deps` or `siso query deps`,
  which print the same format. Objects that were never built are absent."""
  ninja = find_ninja(src_root)
  text = ''
  for command in (
    [ninja, '-C', build_dir, '-t', 'deps'],
    ['siso', 'query', 'deps', '-C', build_dir],
  ):
    for i in range(0, len(outputs), 500):
      proc = subprocess.run(
        command + outputs[i : i + 500], capture_output=True, text=True
      )
      if i == 0 and ('deps not found' in proc.stdout or not proc.stdout.strip()):
        text = ''
        break
      text += proc.stdout
    if 'deps not found' not in text and text.strip():
      break
    text = ''
  deps = {}
  current = None
  for line in text.split('\n'):
    if line.startswith('    ') and current is not None:
      deps[current].append(
        os.path.normpath(os.path.join(build_dir, line.strip()))
      )
    elif ': #deps' in line and '(VALID)' in line:
      current = line.split(':')[0]
      deps[current] = []
    else:
      current = None
  return deps


def resource_dir(src_root=SRC):
  dirs = glob.glob(
    os.path.join(
      src_root, 'third_party', 'llvm-build', 'Release+Asserts', 'lib', 'clang', '*'
    )
  )
  if dirs:
    return sorted(dirs)[-1]
  for clang_bin in (
    'clang',
    'clang-21',
    'clang-20',
    'clang-19',
    '/usr/lib/llvm-21/bin/clang',
  ):
    resolved = shutil.which(clang_bin) if not os.path.isabs(clang_bin) else clang_bin
    if resolved and os.path.exists(resolved):
      proc = subprocess.run(
        [resolved, '-print-resource-dir'], capture_output=True, text=True
      )
      if proc.returncode == 0 and proc.stdout.strip():
        return proc.stdout.strip()
  sys_dirs = glob.glob('/usr/lib/llvm-*/lib/clang/*')
  if sys_dirs:
    return sorted(sys_dirs)[-1]
  sys.exit('no clang resource dir found (checked third_party/llvm-build and system clang)')


class Scan:
  def __init__(self, args):
    self.build_dir = os.path.abspath(args.build_dir)
    self.src_root = os.path.abspath(args.src_root) if args.src_root else SRC
    self.compdb_path = os.path.abspath(args.compdb) if args.compdb else None
    self.out = os.path.abspath(args.out)
    self.jobs = args.jobs or os.cpu_count()
    self.timeout = args.timeout
    self.cache_dir = os.path.abspath(args.cache_dir) if args.cache_dir else None
    self.profile = args.profile
    if args.scope and os.path.exists(args.scope):
      self.rules = read_scope(args.scope)
      self.scope_hash = sha256_file(args.scope)
    else:
      self.rules = [(True, '*')]
      self.scope_hash = 'all'
    if args.oxidizer:
      self.oxidizer = os.path.abspath(args.oxidizer)
    else:
      candidates = [
        os.path.join(self.build_dir, OXIDIZER_NINJA_TARGET),
        os.path.join(self.build_dir, 'oxidizer'),
        os.path.join(self.src_root, 'out', 'Default', OXIDIZER_NINJA_TARGET),
        os.path.join(_REPO_ROOT, 'target', 'release', 'oxidizer'),
        os.path.join(_REPO_ROOT, 'target', 'debug', 'oxidizer'),
      ]
      self.oxidizer = next((c for c in candidates if os.path.exists(c)), candidates[0])
    if args.rustc:
      self.rustc = os.path.abspath(args.rustc)
    else:
      chrome_rustc = os.path.join(
        self.src_root, 'third_party', 'rust-toolchain', 'bin', 'rustc'
      )
      self.rustc = (
        chrome_rustc
        if os.path.exists(chrome_rustc)
        else (shutil.which('rustc') or 'rustc')
      )
    self.resource_dir = resource_dir(self.src_root)
    self.deps = {}

  def ensure_translator(self):
    if os.path.exists(self.oxidizer):
      return
    subprocess.check_call(
      ['autoninja', '-C', self.build_dir, OXIDIZER_NINJA_TARGET]
    )

  def select(self, db):
    by_path = {}
    for e in db:
      f_raw = e['file']
      if f_raw.endswith(('.S', '.s', '.mod.c')):
        continue
      entry_dir = e.get('directory', self.build_dir)
      rel = src_relative(entry_dir, f_raw, self.src_root)
      if not in_scope(self.rules, rel):
        continue
      cand = {
        'path': rel,
        'abs_path': os.path.normpath(os.path.join(entry_dir, f_raw)),
        'directory': entry_dir,
        'output': e.get('output', rel + '.o'),
        'flags': split_command(e['command'], f_raw),
      }
      prev = by_path.get(rel)
      if prev is None or (
        'test' in prev['output'] and 'test' not in cand['output']
      ):
        by_path[rel] = cand
    return [by_path[k] for k in sorted(by_path)]

  def build_objects(self, entries):
    """Compiles the in-scope objects so that generated headers and depfiles
    exist. Objects already present on disk are skipped unless force-built."""
    outputs = [
      e['output']
      for e in entries
      if not os.path.exists(os.path.join(self.build_dir, e['output']))
    ]
    for i in range(0, len(outputs), 500):
      subprocess.check_call(
        ['autoninja', '-C', self.build_dir] + outputs[i : i + 500]
      )

  def cache_key(self, entry, translator_hash):
    inputs = self.deps.get(entry['output'])
    if inputs is None:
      return None
    h = hashlib.sha256()
    h.update(translator_hash.encode())
    profile = self.entry_profile(entry)
    h.update((profile or 'auto').encode())
    h.update('\0'.join(entry['flags']).encode())
    h.update(self.resource_dir.encode())
    for path in [entry.get('abs_path') or os.path.join(self.src_root, entry['path'])] + inputs:
      try:
        h.update(path.encode())
        h.update(sha256_file(path).encode())
      except FileNotFoundError:
        return None
    return h.hexdigest()

  def entry_profile(self, entry):
    if self.profile:
      return self.profile
    return None if entry['path'].endswith('.c') else 'chromium'

  def run_one(self, entry, translator_hash):
    """Returns (report dict, timing dict, cache_hit)."""
    report_path = os.path.join(self.out, 'reports', entry['path'] + '.json')
    model_path = os.path.join(self.out, 'models', entry['path'] + '.rs')
    if os.path.exists(report_path):
      try:
        with open(report_path, encoding='utf-8') as f:
          report = json.load(f)
        if not report.get('scan_error') and not report.get('clang_errors'):
          return report, {'wall_ms': 0}, True
      except Exception:
        pass
    os.makedirs(os.path.dirname(report_path), exist_ok=True)
    os.makedirs(os.path.dirname(model_path), exist_ok=True)

    key = self.cache_key(entry, translator_hash) if self.cache_dir else None
    if key:
      cached = os.path.join(self.cache_dir, key[:2], key)
      if os.path.exists(cached + '.json'):
        with open(cached + '.json', encoding='utf-8') as f:
          report = json.load(f)
        if not os.path.exists(report_path):
          shutil.copyfile(cached + '.json', report_path)
        if os.path.exists(cached + '.rs') and not os.path.exists(model_path):
          shutil.copyfile(cached + '.rs', model_path)
        return report, {'wall_ms': 0}, True

    with tempfile.TemporaryDirectory(prefix='oxid-') as work:
      profile = self.entry_profile(entry)
      profile_args = ['--profile', profile] if profile else []
      command = (
        [
          self.oxidizer,
          entry.get('abs_path') or os.path.join(self.src_root, entry['path']),
          '--report',
          report_path,
          '--rustc',
          self.rustc,
          '--work-dir',
          work,
          '--emit-rust',
          model_path,
        ]
        + profile_args
        + ['--']
        + entry['flags']
        + ['-resource-dir', self.resource_dir]
      )
      started = time.monotonic()
      try:
        proc = subprocess.run(
          command,
          cwd=entry.get('directory') or self.build_dir,
          capture_output=True,
          text=True,
          timeout=self.timeout,
        )
        failure = (
          None
          if proc.returncode == 0
          else f'exit {proc.returncode}: {proc.stderr.strip()}'
        )
      except subprocess.TimeoutExpired:
        failure = f'timeout after {self.timeout}s'
      wall_ms = int((time.monotonic() - started) * 1000)

    if failure:
      report = {
        'source': entry['path'],
        'clang_errors': [],
        'functions': [],
        'scan_error': failure,
      }
      with open(report_path, 'w', encoding='utf-8') as f:
        json.dump(report, f, indent=1)
    else:
      with open(report_path, encoding='utf-8') as f:
        report = json.load(f)
      if key:
        os.makedirs(os.path.dirname(cached), exist_ok=True)
        with open(cached + '.json', 'w', encoding='utf-8') as f:
          json.dump(report, f)
        if os.path.exists(model_path):
          with (
            open(model_path, encoding='utf-8') as f,
            open(cached + '.rs', 'w', encoding='utf-8') as g,
          ):
            g.write(f.read())
    return report, {'wall_ms': wall_ms}, False


def verdict_rows(path, report):
  """One row per function of a report, plus one row for a TU the translator
  could not handle at all."""
  if report.get('scan_error') or report.get('clang_errors'):
    reason = (
      report.get('scan_error') or 'clang error: ' + report['clang_errors'][0]
    )
    return [
      {
        'path': path,
        'usr': '',
        'name': '',
        'line': 0,
        'verdict': 'unknown',
        'codes': [],
        'cpp_line': None,
        'reason': reason,
      }
    ]
  rows = []
  for fn in report['functions']:
    diagnostics = fn.get('diagnostics', [])
    rows.append(
      {
        'path': path,
        'usr': fn.get('usr', ''),
        'name': fn['name'],
        'line': fn['line'],
        'verdict': fn['verdict'],
        'codes': sorted({d['code'] for d in diagnostics}),
        'cpp_line': diagnostics[0]['cpp_line'] if diagnostics else None,
        'kind': rejection_kind(diagnostics, fn.get('verification', '')),
        'reason': fn.get('reason', ''),
      }
    )
  return rows


def rejection_kind(diagnostics, verification=''):
  """`send_sync` when a thread-safety, lock-discipline, or `Send`/`Sync`
  trait obligation failed; `spanning` when a borrow made on one line is
  still live at a call on another (the re-entrancy pattern)
  or the translator rejected a re-entrant call shape; `argument` when every
  line involved is the call's own, that is, a reference into the object was
  passed into an external call. Empty for a function that was not rejected."""
  if not diagnostics:
    return ''
  if verification.startswith(
    ('rejected:thread_safety:', 'rejected:returns_refuted:')
  ):
    return 'send_sync'
  for d in diagnostics:
    code = d.get('code')
    if code in ('thread_safety', 'E0596', 'E0133'):
      return 'send_sync'
    if (
      code == 'E0277'
      and 'CppMutableThroughConstView' not in d.get('message', '')
      and not verification.startswith('rejected:mutation_through_const_view:')
    ):
      return 'send_sync'
  for d in diagnostics:
    if d.get('code') == 'reentrancy':
      return 'spanning'
    if any(
      n.get('cpp_line') is not None and n['cpp_line'] != d['cpp_line']
      for n in d['notes']
    ):
      return 'spanning'
  return 'argument'


def reason_bucket(reason):
  """`outside the subset: lambda` -> `outside the subset: lambda`, with the
  variable parts (names in backquotes or after the third colon of
  `not_verified:`) removed."""
  if reason.startswith('not_verified:'):
    return ':'.join(reason.split(':')[:3])
  out = []
  quoted = False
  for ch in reason:
    if ch == '`':
      quoted = not quoted
      out.append('`_`' if quoted else '')
    elif not quoted:
      out.append(ch)
  return ''.join(out).replace('`_``', '`_`')


def percentile(values, p):
  if not values:
    return 0
  values = sorted(values)
  return values[min(len(values) - 1, int(len(values) * p))]


def main():
  parser = argparse.ArgumentParser(
    description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter
  )
  parser.add_argument('--build-dir', required=True)
  parser.add_argument('--compdb', help='explicit compile_commands.json path')
  parser.add_argument('--src-root', help='source root directory (defaults to Chrome src)')
  parser.add_argument('--oxidizer', help='explicit oxidizer binary path')
  parser.add_argument('--rustc', help='explicit rustc binary path')
  parser.add_argument('--out', required=True, help='directory for this scan')
  parser.add_argument('--scope')
  parser.add_argument('--jobs', type=int)
  parser.add_argument('--timeout', type=int, default=120, help='seconds per TU')
  parser.add_argument(
    '--profile',
    help='explicit oxidizer profile (defaults to chromium for C++ TUs, inferred for .c)',
  )
  parser.add_argument('--cache-dir', help='reuse reports of unchanged TUs')
  parser.add_argument(
    '--build',
    action='store_true',
    help='compile the in-scope objects first (generated '
    'headers and depfiles), and the translator if missing',
  )
  parser.add_argument('--limit', type=int, help='scan only the first N TUs')
  args = parser.parse_args()
  if args.scope is None and not args.compdb and not args.src_root:
    args.scope = DEFAULT_SCOPE

  scan = Scan(args)
  if args.build:
    scan.ensure_translator()
  if not os.path.exists(scan.oxidizer):
    sys.exit(f'{scan.oxidizer} is missing; pass --build')
  translator_hash = sha256_file(scan.oxidizer)[:16]

  started = time.monotonic()
  db = compile_database(scan.build_dir, scan.compdb_path, scan.src_root)
  entries = scan.select(db)
  if args.limit:
    entries = entries[: args.limit]
  print(f'{len(entries)} of {len(db)} translation units in scope', flush=True)
  if args.build and entries:
    scan.build_objects(entries)
  if args.cache_dir:
    scan.deps = recorded_deps(
      scan.build_dir, [e['output'] for e in entries], scan.src_root
    )
    print(
      f'{len(scan.deps)} of {len(entries)} objects have recorded dependencies',
      flush=True,
    )

  os.makedirs(scan.out, exist_ok=True)
  rows = []
  timings = []
  hits = 0
  with concurrent.futures.ThreadPoolExecutor(max_workers=scan.jobs) as pool:
    futures = {
      pool.submit(scan.run_one, e, translator_hash): e for e in entries
    }
    done = 0
    for future in concurrent.futures.as_completed(futures):
      entry = futures[future]
      report, timing, hit = future.result()
      hits += hit
      if not hit:
        timings.append(timing['wall_ms'])
      rows.extend(verdict_rows(entry['path'], report))
      done += 1
      if done % 50 == 0 or done == len(entries):
        print(f'  {done}/{len(entries)}', flush=True)

  rows.sort(key=lambda r: (r['path'], r['line'], r['name']))
  with open(
    os.path.join(scan.out, 'verdicts.jsonl'), 'w', encoding='utf-8'
  ) as f:
    for r in rows:
      f.write(json.dumps(r) + '\n')
  with open(os.path.join(scan.out, 'VERDICTS.txt'), 'w', encoding='utf-8') as f:
    for r in rows:
      detail = ''
      if r['verdict'] == 'non_oxidizable':
        detail = f" {','.join(r['codes'])} at {r['cpp_line']} ({r['kind']})"
      elif r['verdict'] == 'unknown':
        detail = f" ({r['reason']})"
      f.write(f"{r['path']}:{r['line']} {r['name']} {r['verdict']}{detail}\n")

  counts = {'oxidizable': 0, 'non_oxidizable': 0, 'unknown': 0}
  kinds = {'send_sync': 0, 'spanning': 0, 'argument': 0}
  reasons = {}
  for r in rows:
    counts[r['verdict']] += 1
    if r['verdict'] == 'non_oxidizable':
      kinds[r['kind']] += 1
    if r['verdict'] == 'unknown':
      bucket = reason_bucket(r['reason'])
      reasons[bucket] = reasons.get(bucket, 0) + 1
  rev_proc = subprocess.run(
    ['git', 'rev-parse', 'HEAD'], cwd=scan.src_root, capture_output=True, text=True
  )
  revision = rev_proc.stdout.strip() if rev_proc.returncode == 0 else 'unknown'
  summary = {
    'revision': revision,
    'build_dir': scan.build_dir,
    'translator': translator_hash,
    'scope': scan.scope_hash,
    'translation_units': len(entries),
    'cache_hits': hits,
    'functions': counts,
    'rejections': kinds,
    'unknown_reasons': dict(sorted(reasons.items(), key=lambda kv: -kv[1])),
    'translator_wall_ms': {
      'p50': percentile(timings, 0.5),
      'p90': percentile(timings, 0.9),
      'p99': percentile(timings, 0.99),
      'max': max(timings, default=0),
    },
    'scan_wall_s': int(time.monotonic() - started),
    'jobs': scan.jobs,
  }
  with open(os.path.join(scan.out, 'summary.json'), 'w', encoding='utf-8') as f:
    json.dump(summary, f, indent=2)
  print(
    json.dumps(
      {k: v for k, v in summary.items() if k != 'unknown_reasons'}, indent=2
    )
  )
  print('top unknown reasons:')
  for reason, n in list(summary['unknown_reasons'].items())[:15]:
    print(f'  {n:6d}  {reason}')
  return 0


if __name__ == '__main__':
  sys.exit(main())
