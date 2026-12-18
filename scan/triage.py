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

"""Turns the rejections of a scan into a review queue: one bundle per
non-oxidizable function with everything a reader (or a model in front of
the reader) needs, in priority order, deduplicated against earlier
decisions.

  triage.py --scan <scan dir> --out <queue dir> [--delta delta.json]
            [--decisions decisions.json] [--filter-cmd CMD] [--limit N]

Writes <queue dir>/queue.json and <queue dir>/NNN_<function>.md. With
--filter-cmd, each bundle is passed on stdin to CMD, which must print a JSON
object {"confidence": 0..1, "rationale": "...", "proposal": "..."}; the
result is attached to the queue entry. Without it the queue is ordered by
the priority rules alone. Nothing here files a bug.
"""

import argparse
import json
import os
import re
import subprocess
import sys

_SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
_REPO_ROOT = os.path.dirname(_SCRIPT_DIR)
_FOUR_UP = os.path.dirname(os.path.dirname(_REPO_ROOT))
SRC = (
  _FOUR_UP
  if os.path.exists(os.path.join(_FOUR_UP, 'DEPS'))
  and os.path.exists(os.path.join(_FOUR_UP, 'third_party'))
  else _REPO_ROOT
)

# Where the non-oxidizability signal is strongest.
DIRECTORY_PRIORITY = ['components/', 'content/', 'chrome/browser/', 'chrome/']


def fingerprint(row):
  return f"{row['path']}|{row['usr']}|{','.join(row['codes'])}|{(row['cpp_line'] or 0) - row['line']}"


def directory_rank(path):
  for i, prefix in enumerate(DIRECTORY_PRIORITY):
    if path.startswith(prefix):
      return i
  return len(DIRECTORY_PRIORITY)


def history_by_path(paths):
  """For each of `paths`: the number of commits touching it in the last
  year and the three most recent of them, from one walk of the history (a
  walk per file takes seconds each on this repository)."""
  wanted = set(paths)
  history = {p: {'churn_1y': 0, 'recent': []} for p in paths}
  if not wanted:
    return history
  prefixes = (
    sorted(wanted)
    if len(wanted) <= 500
    else sorted({p.split('/')[0] for p in wanted})
  )
  out = subprocess.run(
    [
      'git',
      'log',
      '--since=1 year ago',
      '--format=@@ %h %ad %an: %s',
      '--date=short',
      '--name-only',
      '--',
    ]
    + prefixes,
    cwd=SRC,
    text=True,
    capture_output=True,
  ).stdout
  commit = ''
  for line in out.split('\n'):
    if line.startswith('@@ '):
      commit = line[3:]
    elif line in wanted:
      entry = history[line]
      entry['churn_1y'] += 1
      if len(entry['recent']) < 3:
        entry['recent'].append(commit)
  return history


def nearest(path, name):
  d = os.path.dirname(path)
  while True:
    candidate = os.path.join(SRC, d, name)
    if os.path.exists(candidate):
      return os.path.join(d, name)
    if not d:
      return None
    d = os.path.dirname(d)


def function_source(path, start, next_start, flagged):
  """Lines of the function with the flagged ones marked."""
  with open(os.path.join(SRC, path), encoding='utf-8', errors='replace') as f:
    lines = f.read().split('\n')
  end = min(len(lines), (next_start - 1) if next_start else start + 60)
  # Stop at the function's closing brace at column 0 when there is one.
  for i in range(start, end):
    if lines[i - 1].startswith('}'):
      end = i
      break
  out = []
  for i in range(start, end + 1):
    mark = '>>' if i in flagged else '  '
    out.append(f'{mark} {i:5d} | {lines[i - 1]}')
  return '\n'.join(out)


def header_source(path, name):
  """Class declaration excerpt from the paired header (inheritance + fields)."""
  parts = name.split('::')
  if len(parts) < 2:
    return ''
  cls = parts[-2]
  hdr_rel = None
  for ext in ('.h', '.hpp'):
    cand = re.sub(r'\.(c|cc|cpp|cxx|mm)$', ext, path)
    if cand != path and os.path.exists(os.path.join(SRC, cand)):
      hdr_rel = cand
      break
  if not hdr_rel:
    return ''
  hdr_abs = os.path.join(SRC, hdr_rel)
  with open(hdr_abs, encoding='utf-8', errors='replace') as f:
    lines = f.read().split('\n')
  pat = re.compile(rf'^(\s*)(?:class|struct)\s+(?:\w+\s+)*{re.escape(cls)}\b')
  start = None
  indent = ''
  for idx, line in enumerate(lines):
    m = pat.match(line)
    if m and not line.rstrip().endswith(';'):
      start = idx
      indent = m.group(1)
      break
  if start is None:
    return ''
  end = min(len(lines) - 1, start + 400)
  close_pat = re.compile(rf'^{re.escape(indent)}\}};')
  for idx in range(start + 1, len(lines)):
    if close_pat.match(lines[idx]):
      end = idx
      break
  span = list(range(start, end + 1))
  if len(span) > 100:
    span = span[:25] + [-1] + span[-75:]
  out = [f'// {hdr_rel}']
  for idx in span:
    if idx == -1:
      out.append('       |   // ...')
    else:
      out.append(f'   {idx + 1:5d} | {lines[idx]}')
  return '\n'.join(out)


def rust_names(name):
  """The names the translator may have given `Record::Name`: the method,
  `__ctor` / `__dtor` for a constructor or destructor, `Record__Name` for a
  static member function."""
  parts = name.split('::')
  last = parts[-1]
  if len(parts) == 1:
    return [last]
  if last.startswith('~'):
    return ['__dtor']
  if last == parts[-2]:
    return ['__ctor']
  return [last, f'{parts[-2]}__{last}']


def model_source(scan_dir, path, name, rust_symbol=None):
  model = os.path.join(scan_dir, 'models', path + '.rs')
  if not os.path.exists(model):
    return ''
  with open(model, encoding='utf-8') as f:
    text = f.read()
  if rust_symbol:
    m = re.search(
      r'^(pub fn (?:__oxidized_\w+_)?%s(?:<|\().*?\n\}\n)'
      % re.escape(rust_symbol),
      text,
      re.S | re.M,
    )
    if m:
      return m.group(1)
  for rust_name in rust_names(name):
    for pattern in (r'^(    fn %s\(.*?\n    \}\n)', r'^(fn %s\(.*?\n\}\n)'):
      m = re.search(pattern % re.escape(rust_name), text, re.S | re.M)
      if m:
        return m.group(1)
  return ''


def bundle(scan_dir, row, report_fn, next_start, recent):
  flagged = set()
  diagnostics = report_fn.get('diagnostics', [])
  for d in diagnostics:
    flagged.add(d['cpp_line'])
    flagged.update(n['cpp_line'] for n in d['notes'] if n['cpp_line'])
  owners = nearest(row['path'], 'OWNERS')
  metadata = nearest(row['path'], 'DIR_METADATA')
  parts = [
    f"# {row['name']}",
    '',
    f"File: {row['path']}:{row['line']}",
    f"Verdict: non_oxidizable ({', '.join(row['codes'])}, {row.get('kind', '')}) "
    f"at line {row['cpp_line']}",
    f"OWNERS: {owners or 'none'}",
    f"DIR_METADATA: {metadata or 'none'}",
    '',
    '## What rustc rejected',
    '',
  ]
  for d in diagnostics:
    parts.append(f"- {d['code']} at line {d['cpp_line']}: {d['message']}")
    for n in d['notes']:
      parts.append(f"  - line {n['cpp_line']}: {n['label']}")
  hdr = header_source(row['path'], row['name'])
  if hdr:
    parts += [
      '',
      '## Class declaration',
      '',
      '```',
      hdr,
      '```',
    ]
  parts += [
    '',
    '## C++',
    '',
    '```',
    function_source(row['path'], row['line'], next_start, flagged),
    '```',
    '',
    '## Shadow model',
    '',
    '```rust',
    model_source(
      scan_dir, row['path'], row['name'], report_fn.get('rust_symbol')
    )
    or '(not found)',
    '```',
    '',
    '## Recent commits',
    '',
    '\n'.join(recent) or '(none)',
    '',
  ]
  return '\n'.join(parts)


def main():
  parser = argparse.ArgumentParser(
    description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter
  )
  parser.add_argument('--scan', required=True)
  parser.add_argument('--out', required=True)
  parser.add_argument('--delta', help='delta.json; its new_rejections go first')
  parser.add_argument(
    '--decisions', help='JSON {fingerprint: decision} from earlier reviews'
  )
  parser.add_argument(
    '--filter-cmd', help='command that scores a bundle (stdin) as JSON'
  )
  parser.add_argument('--limit', type=int, default=100)
  parser.add_argument(
    '--src-root',
    help='source root directory (defaults to src_root recorded in scan summary.json)',
  )
  args = parser.parse_args()
  global SRC
  if args.src_root:
    SRC = os.path.abspath(args.src_root)
  else:
    summary_path = os.path.join(args.scan, 'summary.json')
    if os.path.exists(summary_path):
      with open(summary_path, encoding='utf-8') as f:
        recorded_root = json.load(f).get('src_root')
      if recorded_root and os.path.isdir(recorded_root):
        SRC = os.path.abspath(recorded_root)

  rows = []
  with open(os.path.join(args.scan, 'verdicts.jsonl'), encoding='utf-8') as f:
    for line in f:
      r = json.loads(line)
      if r['verdict'] == 'non_oxidizable':
        rows.append(r)
  decisions = {}
  if args.decisions and os.path.exists(args.decisions):
    with open(args.decisions, encoding='utf-8') as f:
      decisions = json.load(f)
  new_first = set()
  if args.delta:
    with open(args.delta, encoding='utf-8') as f:
      new_first = {fingerprint(r) for r in json.load(f)['new_rejections']}

  all_candidates = [r for r in rows if fingerprint(r) not in decisions]

  def tier_key(r):
    return (
      fingerprint(r) not in new_first,
      r.get('kind') not in ('send_sync', 'spanning'),
      r.get('kind') != 'send_sync',
      'reentrancy' not in r['codes'],
      directory_rank(r['path']),
    )

  all_candidates.sort(key=tier_key)
  if len(all_candidates) > args.limit > 0:
    cutoff_tier = tier_key(all_candidates[args.limit - 1])
    candidates = [r for r in all_candidates if tier_key(r) <= cutoff_tier]
  else:
    candidates = all_candidates

  history = history_by_path(sorted({r['path'] for r in candidates}))
  churn_cache = {p: h['churn_1y'] for p, h in history.items()}
  # New rejections first; then Send/Sync + thread-safety and the
  # borrow-across-a-call shape before a reference merely passed into a call;
  # then by directory and churn.
  candidates.sort(
    key=lambda r: (
      *tier_key(r),
      -churn_cache[r['path']],
      r['path'],
      r['line'],
    )
  )
  candidates = candidates[: args.limit]

  # Function order within each file, to bound the source excerpt.
  starts = {}
  with open(os.path.join(args.scan, 'verdicts.jsonl'), encoding='utf-8') as f:
    for line in f:
      r = json.loads(line)
      starts.setdefault(r['path'], []).append(r['line'])

  os.makedirs(args.out, exist_ok=True)
  queue = []
  for i, r in enumerate(candidates, 1):
    with open(
      os.path.join(args.scan, 'reports', r['path'] + '.json'), encoding='utf-8'
    ) as f:
      report = json.load(f)
    report_fn = next(
      fn for fn in report['functions'] if fn.get('usr') == r['usr']
    )
    later = sorted(s for s in starts[r['path']] if s > r['line'])
    text = bundle(
      args.scan,
      r,
      report_fn,
      later[0] if later else None,
      history[r['path']]['recent'],
    )
    name = re.sub(r'[^A-Za-z0-9_]+', '_', r['name'])
    bundle_path = os.path.join(args.out, f'{i:03d}_{name}.md')
    with open(bundle_path, 'w', encoding='utf-8') as f:
      f.write(text)
    entry = {
      'rank': i,
      'path': r['path'],
      'line': r['line'],
      'name': r['name'],
      'codes': r['codes'],
      'cpp_line': r['cpp_line'],
      'kind': r.get('kind', ''),
      'fingerprint': fingerprint(r),
      'new': fingerprint(r) in new_first,
      'churn_1y': churn_cache[r['path']],
      'bundle': os.path.basename(bundle_path),
    }
    if args.filter_cmd:
      proc = subprocess.run(
        args.filter_cmd, shell=True, input=text, text=True, capture_output=True
      )
      try:
        entry['filter'] = json.loads(proc.stdout)
      except json.JSONDecodeError:
        entry['filter'] = {'error': proc.stderr.strip()[:500]}
    queue.append(entry)

  if args.filter_cmd:
    queue.sort(
      key=lambda e: (-float(e.get('filter', {}).get('confidence', 0.0)), e['rank'])
    )
    for idx, e in enumerate(queue, 1):
      e['rank'] = idx

  with open(os.path.join(args.out, 'queue.json'), 'w', encoding='utf-8') as f:
    json.dump(queue, f, indent=1)
  print(
    f'{len(rows)} rejections, {len(rows) - len(candidates)} already decided or beyond '
    f'--limit, {len(queue)} bundles in {args.out}'
  )
  for e in queue[:20]:
    flag = ' NEW' if e['new'] else ''
    conf = (
      f" conf={e['filter']['confidence']:.2f}"
      if 'filter' in e and 'confidence' in e['filter']
      else ''
    )
    print(
      f"  {e['rank']:3d} {e['path']}:{e['line']} {e['name']} "
      f"{','.join(e['codes'])} {e['kind']}{conf}{flag}"
    )
  return 0


if __name__ == '__main__':
  sys.exit(main())
