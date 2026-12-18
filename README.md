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
  are supported). Built-in out-of-line contracts for Abseil (`src/abseil.rs`)
  apply under both `cpp` and `chromium` profiles; Chromium, Blink, Oilpan, and
  JNI contracts (`src/chrome.rs`) apply under `chromium`.
* `CONTRACTS.md`: Reference for all supported `rust::*`, `gsl::*`, `clang::*`,
  and thread-safety contract annotations.
* `tests/`: Standalone Rust integration tests runnable via `cargo test`
  (including standalone coverage of all 11 canonical bug archetypes).
* `testdata/` and `check_testdata.py`: Golden translation and verdict test suite.
* `specimens/`: Synthetic C++ regression specimens covering ownership,
  aliasing, and concurrency bug archetypes.
* `scan/`: Batch scripts (`scan.py`, `triage.py`, `delta.py`,
  `check_contracts.py`) for running `oxidizer` across a build directory or
  `compile_commands.json`, triaging findings, and auditing built-in contracts.

## Requirements

* Rust toolchain 1.85 or newer (`cargo` and `rustc`; the crate compiles as Rust
  edition 2021 and invokes `rustc --edition=2024` to check generated shadow
  models).
* `libclang` (LLVM 21+, required for `clang_visitCXXMethods`; tested with LLVM
  21 and 24). Set `LIBCLANG_PATH` when `libclang` is not in the default linker
  search path (for example, `LIBCLANG_PATH=/usr/lib/llvm-21/lib` on
  Debian/Ubuntu or `LIBCLANG_PATH=$(brew --prefix llvm)/lib` on macOS).
  `build.rs` embeds `-Wl,-rpath,$LIBCLANG_PATH` so the built binary locates
  `libclang` at runtime.

## Building and Running

```bash
LIBCLANG_PATH=/usr/lib/llvm-21/lib cargo build --release
./target/release/oxidizer path/to/file.cc \
  --report report.json \
  --emit-rust model.rs \
  -- -std=c++20
```

### CLI Options

* `--report <path>`: Output path for the JSON analysis report (required unless
  `--audit-chrome-contracts` is used).
* `--emit-rust <path>`: Optional. Write the generated Rust shadow module.
* `--rustc <path>`: Optional. Explicit path to `rustc` (defaults to bundled
  Chromium toolchain if present, else `rustc` on `PATH`).
* `--work-dir <dir>`: Optional. Directory for temporary `rustc` verification
  artifacts (defaults to the system temporary directory).
* `--profile <cpp|chromium|c|linux-kernel>`: Optional. Analysis profile. When
  omitted, inferred from the file extension and clang flags (`-D__KERNEL__` or
  `-D__ANDROID_COMMON_KERNEL__` selects `linux-kernel`; `.c` or `-x c` /
  `-std=c*` selects plain `c`; everything else selects `cpp`). `cpp` loads
  standard library contracts (`oxid_std_contracts.h`) and Abseil contracts
  (`src/abseil.rs`). Chromium domain rules and out-of-line contracts
  (`src/chrome.rs`) apply only under `chromium`. Plain `c` stays fail-closed on
  mutable globals and external pointer escapes; Linux kernel domain rules apply
  only under `linux-kernel`.
* `--contracts <header>`: Optional, repeatable. Pre-include an additional
  contract header (`-include <header>`).
* `--no-default-contracts`: Optional. Disable automatic pre-inclusion of
  `oxid_std_contracts.h` / `oxid_kernel_contracts.h` and built-in out-of-line
  Abseil and Chromium contracts.
* `--audit-chrome-contracts <path>`: Optional. Walk declarations in the parsed
  TU (including included headers) and write a JSON report of matched and
  unmatched built-in contract rules (`src/chrome.rs` and `src/abseil.rs`) to
  detect upstream signature drift.
* `-- <clang-flags...>`: Flags forwarded to `libclang`.

## Running Tests

```bash
LIBCLANG_PATH=/usr/lib/llvm-21/lib cargo test
```

## Security and Vulnerability Reporting

Eligibility for the [Google Open Source Software Vulnerability Rewards Program](https://bughunters.google.com/open-source-security) is determined by the [Google Open Source Software Vulnerability Reward Program Rules](https://bughunters.google.com/about/rules/open-source/google-open-source-software-vulnerability-reward-program-rules).

## License

Licensed under the [Apache License, Version 2.0](LICENSE).
