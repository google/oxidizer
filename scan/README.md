# Scanning a build directory

These scripts run the standalone `oxidizer` binary over a Chromium checkout or
any C/C++ project that produces a Ninja build directory or
`compile_commands.json`.

The translator (`oxidizer`, built with `cargo build --release` at the
repository root) gives a verdict per function of one translation unit. The
scripts here run it across a compile database, compare scans, turn rejections
into a prioritized review queue, and audit built-in contract rules against real
headers.

## Quick start

Scanning a Chromium checkout out of tree:

```bash
cargo build --release
scan/scan.py --src-root /path/to/chromium/src \
    --build-dir /path/to/chromium/src/out/android_x64 \
    --out /tmp/scans/1 --cache-dir /tmp/oxid_cache --build
scan/delta.py /tmp/scans/0 /tmp/scans/1 --out /tmp/delta.json
scan/triage.py --scan /tmp/scans/1 --out /tmp/queue --delta /tmp/delta.json
```

Scanning any CMake or `compile_commands.json` C++ project (with standard
library and Abseil contracts enabled automatically under `--profile=cpp`):

```bash
cmake -S /path/to/project -B /tmp/build -DCMAKE_EXPORT_COMPILE_COMMANDS=ON
scan/scan.py --src-root /path/to/project \
    --compdb /tmp/build/compile_commands.json --out /tmp/scans/1
scan/triage.py --scan /tmp/scans/1 --out /tmp/queue
```

## `scan.py`

The compile database (`--compdb`, `<build-dir>/compile_commands.json`, or
`ninja -t compdb -x cxx`) decides which files exist and with which flags they
compile; the translator sees each file exactly as the compiler did, plus the
toolchain's `-resource-dir`.

- **Translator binary**: defaults to `target/release/oxidizer` (honoring
  `CARGO_TARGET_DIR`, then `target/debug/oxidizer`, then `PATH`). Pass
  `--oxidizer <path>` to override, or `--build` to run `cargo build --release`
  when the binary is missing and compile missing in-scope object files for
  generated headers and depfiles.
- **Profile selection**: when `--profile` is omitted, C++ files under a
  Chromium checkout (detected by `DEPS` and `third_party/` under `--src-root`)
  default to `chromium`, while non-Chromium projects and `.c` files defer to
  `oxidizer`'s language inference (`cpp` with standard library and Abseil
  contracts, `c`, or `linux-kernel`).
- **Scope**: `--scope` selects translation units by path relative to
  `--src-root` using the `+`/`-` glob format in `scope.txt`. On Chromium
  checkouts without `--compdb`, `scan/scope.txt` is used by default; on other
  projects or explicit `--compdb` inputs, all translation units under
  `--src-root` are scanned unless `--scope` is given.
- **Caching**: under `--cache-dir`, each translation unit is cached by the
  translator binary hash, profile, flags, resource directory, source file, and
  recorded header dependencies (`ninja -t deps` or `siso query deps`). `--jobs`
  (default: CPU count) and `--timeout` (default 120s per TU) bound the run.

Outputs under `--out`:

| Path | Contents |
|---|---|
| `reports/<path>.json` | The translator's report for the unit. |
| `models/<path>.rs` | The shadow model for the unit, the first thing to read when a verdict is surprising. |
| `verdicts.jsonl` | One line per function: `path`, `usr`, `name`, `line`, `verdict`, `codes`, `kind`, `cpp_line`, `reason`. |
| `VERDICTS.txt` | The same, one readable line per function. |
| `summary.json` | Counts per verdict, rejections per kind, a histogram of `unknown` reasons with variable parts removed, translator wall-time percentiles, and scan metadata (`revision`, `src_root`, `build_dir`, `profile`, `translator`, `scope`). |

A rejection has a `kind`: `send_sync` when a thread-safety, lock-discipline, or
`Send`/`Sync` obligation failed; `spanning` when a borrow made on one line is
still live at a call on a later line (the re-entrancy pattern); `argument` when
every line involved is the call's own, that is, a reference into the object was
passed into an external call.

## `delta.py`

Compares two scans function by function. A function is identified by
`(path, usr)`, so a verdict that merely moved with an unrelated edit is not a
change. The output lists `new_rejections`, `fixed`, `changed_shape`,
`now_covered`, `now_unknown`, `added` and `removed` functions. Two scans are
comparable only when the same translator produced them; across translator
versions a verdict change may be the translator's doing, so the tool reports
coverage movement only.

## `triage.py`

Writes one bundle per rejected function, `NNN_<function>.md`, and `queue.json`
with the order. A bundle holds what a reader (or a model in front of the
reader) needs and nothing that requires the build directory: the C++ of the
function with the flagged lines marked, the paired header's class declaration
(inheritance and member fields), the translator's notes, the function's part of
the shadow model, the nearest `OWNERS` and `DIR_METADATA`, and recent commits
touching the file. It reads `src_root` automatically from `<scan>/summary.json`
unless overridden with `--src-root`.

The order is: functions that `--delta` lists as `new_rejections` first, then
`send_sync` and `spanning` before `argument`, then directory (`components/`
before `chrome/`, tests last), then recently changed files first. `--decisions`
takes a JSON map from a rejection's fingerprint (`path`, `usr`, codes, flagged
lines) to an earlier decision, and such functions are left out of the queue.
`--filter-cmd CMD` pipes each bundle to `CMD`, which prints
`{"confidence", "rationale", "proposal"}` and attaches its answer to the queue
entry. Nothing here files a bug.

## `check_contracts.py`

Audits built-in out-of-line contract rules (`src/chrome.rs` and `src/abseil.rs`)
against real C++ translation units via `oxidizer --audit-chrome-contracts` to
catch upstream namespace, class, or method signature drift:

```bash
scan/check_contracts.py --src-root /path/to/chromium/src \
    --build-dir /path/to/chromium/src/out/android_x64 --limit 64
```

Pass `--fail-on-unmatched` to exit non-zero if any built-in rule matched zero
declarations across the audited translation units.
