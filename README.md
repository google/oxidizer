# Oxidizer

A C++ or C function is *oxidizable* when a deterministic translator can turn it
into safe Rust (`#![forbid(unsafe_code)]`) that `rustc` accepts. The generated
Rust is a shadow model, type-checked with `rustc --emit=metadata` and
discarded; the output is the verdict per function (`oxidizable`,
`non_oxidizable`, or `unknown`) and, for a rejected function, the C++ source
lines that the borrow or trait checker objects to. The goal is to verify
aliasing, concurrency (`Send` / `Sync`), and lifetime invariants in C++ and C
code without migrating the production codebase.

## Repository Layout

* `src/`: The libclang-based C++/C AST analyzer and safe-Rust shadow-model
  translator (`oxidizer`).
* `oxid_std_contracts.h`, `oxid_kernel_contracts.h`: Header-level lifetime,
  borrow, and thread-safety contract annotations (both libc++ and libstdc++
  are supported). Chromium, Blink, Abseil, Oilpan, and JNI contracts are
  maintained in a single source of truth in `src/chrome.rs`.
* `CONTRACTS.md`: Reference for all supported `rust::*`, `gsl::*`, `clang::*`,
  and thread-safety contract annotations.
* `tests/`: Standalone Rust integration tests runnable via `cargo test`.
* `testdata/` and `check_testdata.py`: Golden translation and verdict test suite.
* `specimens/`: Synthetic C++ regression specimens covering ownership,
  aliasing, and concurrency bug archetypes.
* `scan/`: Batch scripts (`scan.py`, `triage.py`, `delta.py`) for running
  `oxidizer` across a build directory and triaging findings.

## Requirements

* Rust toolchain 1.85 or newer (`cargo` and `rustc`, supporting Rust edition 2024).
* `libclang` (LLVM 19+; tested with LLVM 21). Set `LIBCLANG_PATH` if
  `libclang.so` is not in the default linker search path (for example,
  `LIBCLANG_PATH=/usr/lib/llvm-21/lib`).

## Building and Running

```bash
LIBCLANG_PATH=/usr/lib/llvm-21/lib cargo build --release
./target/release/oxidizer path/to/file.cc \
  --report report.json \
  --emit-rust model.rs \
  -- -std=c++20
```

### CLI Options

* `--report <path>`: Required. Output path for the JSON analysis report.
* `--emit-rust <path>`: Optional. Write the generated Rust shadow module.
* `--rustc <path>`: Optional. Explicit path to `rustc` (defaults to bundled
  Chromium toolchain if present, else `rustc` on `PATH`).
* `--work-dir <dir>`: Optional. Directory for temporary `rustc` verification
  artifacts (defaults to the system temporary directory).
* `--profile <cpp|chromium|c|linux-kernel>`: Optional. Analysis profile. When
  omitted, inferred from the file extension and clang flags (`-D__KERNEL__` or
  `-D__ANDROID_COMMON_KERNEL__` selects `linux-kernel`; `.c` or `-x c` /
  `-std=c*` selects plain `c`; everything else selects pure `cpp`). Pure `cpp`
  loads only standard library contracts (`oxid_std_contracts.h`). Chromium
  domain rules and out-of-line contracts apply only under `chromium`. Plain `c`
  stays fail-closed on mutable globals and external pointer escapes; Linux
  kernel domain rules apply only under `linux-kernel`.
* `--contracts <header>`: Optional, repeatable. Pre-include an additional
  contract header (`-include <header>`).
* `--no-default-contracts`: Optional. Disable automatic pre-inclusion of
  `oxid_std_contracts.h` / `oxid_kernel_contracts.h` and built-in out-of-line
  core library contracts.
* `--audit-chrome-contracts <path>`: Optional. Walk declarations in the parsed
  TU (including included headers) and write a JSON report of matched and
  unmatched `src/chrome.rs` contract rules to detect upstream signature drift.
* `-- <clang-flags...>`: Flags forwarded to `libclang`.

## Running Tests

```bash
LIBCLANG_PATH=/usr/lib/llvm-21/lib cargo test
```

## Security and Vulnerability Reporting

Eligibility for the [Google Open Source Software Vulnerability Rewards Program](https://bughunters.google.com/open-source-security) is determined by the [Google Open Source Software Vulnerability Reward Program Rules](https://bughunters.google.com/about/rules/open-source/google-open-source-software-vulnerability-reward-program-rules).

## License

Licensed under the [Apache License, Version 2.0](LICENSE).
