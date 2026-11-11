# Scanning a build directory

These scripts run against a Chromium checkout and its build directory.

The translator (`oxidizer`, built from `../src/`) gives a verdict per function of one
translation unit. The three scripts here run it over a build directory, keep
the result as a *scan*, compare scans, and turn the rejections of a scan into
a review queue. They are the Phase 1 machinery around the translator; the
translator itself is a black box to them.

```
tools/oxidizable/scan/scan.py --build-dir out/android_x64 --out /tmp/scans/1 \
    --cache-dir /tmp/oxid_cache --build
tools/oxidizable/scan/delta.py /tmp/scans/0 /tmp/scans/1 --out /tmp/delta.json
tools/oxidizable/scan/triage.py --scan /tmp/scans/1 --out /tmp/queue \
    --delta /tmp/delta.json
```

## `scan.py`

The compile database of the build directory (`ninja -t compdb`) decides
which files exist and with which flags they compile; the translator sees each
file exactly as the compiler did, plus the toolchain's `-resource-dir`. The
build directory must contain the translator (`clang_x64/oxidizer` in an
Android build directory, `oxidizer` otherwise) and, for the generated headers
the in-scope files include, the in-scope objects; `--build` compiles those
objects first.

`--scope` (default `scope.txt` next to the script) selects translation units
by path relative to `//src`, with the format described at the top of that
file. A scope is the unit of adoption: a directory is in Phase 1 when its
globs are in a scope file.

Each translation unit is cached under `--cache-dir` by the content of
everything that decides a verdict: the translator binary, the flags, the
source, and every header the compile read (from `ninja -t deps`, or
`siso query deps` in a siso build directory). A second scan of an unchanged
tree costs hashing and nothing else. `--jobs` (default: the CPU count) and
`--timeout` (seconds per unit, default 120; a unit that times out is reported
as a translator error) bound the run.

Outputs under `--out`:

| Path | Contents |
|---|---|
| `reports/<path>.json` | The translator's report for the unit. |
| `models/<path>.rs` | The shadow model for the unit, the first thing to read when a verdict is surprising. |
| `verdicts.jsonl` | One line per function: `path`, `usr`, `name`, `line`, `verdict`, `codes`, `kind`, `cpp_line`, `reason`. |
| `VERDICTS.txt` | The same, one readable line per function. |
| `summary.json` | Counts per verdict, rejections per kind, a histogram of `unknown` reasons with the variable parts removed, translator wall time percentiles, and the identity of the scan: revision, translator hash, scope hash, build directory. |

A rejection has a `kind`: `spanning` when a borrow made on one line is still
live at a call on a later line (the re-entrancy pattern), `argument` when every line involved is the call's own, that is,
a reference into the object was passed into an external call. Both are sound
under the model; `spanning` is the one that finds bugs, so the queue ranks it
first.

## `delta.py`

Compares two scans function by function. A function is identified by
`(path, usr)`, so a verdict that merely moved with an unrelated edit is not a
change. The output lists `new_rejections`, `fixed`, `changed_shape`,
`now_covered`, `now_unknown`, `added` and `removed` functions. Two
scans are comparable only when the same translator produced them; across
translator versions a verdict change may be the translator's doing, so the
tool then reports coverage movement only.

## `triage.py`

Writes one bundle per rejected function, `NNN_<function>.md`, and
`queue.json` with the order. A bundle holds what a reader (or a model in
front of the reader) needs and nothing that requires the build directory:
the C++ of the function with the flagged lines marked, the paired header's
class declaration (inheritance and member fields), the translator's
notes, the function's part of the shadow model, the nearest `OWNERS` and
`DIR_METADATA`, and the recent commits touching the file.

The order is: functions that `--delta` lists as `new_rejections` first, then
`send_sync` and `spanning` before `argument`, then directory (`components/`
before `chrome/`, tests last), then recently changed files first. `--decisions`
takes a JSON map from a rejection's fingerprint (`path`, `usr`, codes,
flagged lines) to an earlier decision, and such functions are left out of
the queue, so a rejection is looked at once. `--filter-cmd CMD` pipes each
bundle to `CMD`, which prints `{"confidence", "rationale", "proposal"}` and
has its answer attached to the queue entry. Nothing here files a bug.
