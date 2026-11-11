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

"""Compares two scans and lists what changed per function.

  delta.py <old scan dir> <new scan dir> [--out delta.json]

A function is identified by (path, usr), so a verdict that merely moved
with an unrelated edit is not a change. Two scans are comparable only when
the same translator produced them; across translator versions the tool
reports coverage movement only, since a verdict change may then be the
translator's doing rather than the code's.
"""

import argparse
import json
import os
import sys


def load(scan_dir):
  with open(os.path.join(scan_dir, 'summary.json'), encoding='utf-8') as f:
    summary = json.load(f)
  rows = {}
  with open(os.path.join(scan_dir, 'verdicts.jsonl'), encoding='utf-8') as f:
    for line in f:
      r = json.loads(line)
      if r['usr']:
        rows[(r['path'], r['usr'])] = r
  return summary, rows


def shape(row):
  """What a rejection looks like, independent of absolute line numbers."""
  return (tuple(row['codes']), (row['cpp_line'] or 0) - row['line'])


def main():
  parser = argparse.ArgumentParser(
    description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter
  )
  parser.add_argument('old')
  parser.add_argument('new')
  parser.add_argument('--out')
  args = parser.parse_args()

  old_summary, old = load(args.old)
  new_summary, new = load(args.new)
  comparable = old_summary['translator'] == new_summary['translator']

  delta = {
    'old': {
      'revision': old_summary['revision'],
      'translator': old_summary['translator'],
    },
    'new': {
      'revision': new_summary['revision'],
      'translator': new_summary['translator'],
    },
    'comparable': comparable,
    'new_rejections': [],
    'fixed': [],
    'changed_shape': [],
    'now_covered': [],
    'now_unknown': [],
    'added': [],
    'removed': [],
  }
  for key, row in new.items():
    before = old.get(key)
    if before is None:
      # A function that did not exist before and is rejected now is a new
      # rejection, whatever its history.
      target = (
        'new_rejections' if row['verdict'] == 'non_oxidizable' else 'added'
      )
      delta[target].append(row)
      continue
    was, now = before['verdict'], row['verdict']
    if was == 'unknown' and now != 'unknown':
      delta['now_covered'].append(row)
    elif was != 'unknown' and now == 'unknown':
      delta['now_unknown'].append(row)
    elif now == 'non_oxidizable' and was == 'oxidizable':
      delta['new_rejections'].append(row)
    elif now == 'oxidizable' and was == 'non_oxidizable':
      delta['fixed'].append(row)
    elif now == was == 'non_oxidizable' and shape(row) != shape(before):
      delta['changed_shape'].append(row)
  for key, row in old.items():
    if key not in new:
      delta['removed'].append(row)

  if not comparable:
    # Verdict changes across translators are not attributed to the code.
    for k in ('new_rejections', 'fixed', 'changed_shape'):
      delta[k] = []

  print(
    f"{args.old} ({old_summary['revision'][:12]}, translator {old_summary['translator']})"
  )
  print(
    f"-> {args.new} ({new_summary['revision'][:12]}, translator {new_summary['translator']})"
  )
  if not comparable:
    print(
      'translator differs: verdict changes are not reported, coverage changes are'
    )
  for k in (
    'new_rejections',
    'fixed',
    'changed_shape',
    'now_covered',
    'now_unknown',
    'added',
    'removed',
  ):
    print(f'{k}: {len(delta[k])}')
    for row in delta[k][:20]:
      detail = ','.join(row['codes']) if row['codes'] else row['verdict']
      print(f"  {row['path']}:{row['line']} {row['name']} {detail}")
  if args.out:
    with open(args.out, 'w', encoding='utf-8') as f:
      json.dump(delta, f, indent=1)
  return 0


if __name__ == '__main__':
  sys.exit(main())
