# Oxidizer

A C++ function is *oxidizable* when a deterministic translator can turn it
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
* `oxid_std_contracts.h`, `oxid_chrome_contracts.h`, `oxid_kernel_contracts.h`:
  Header-level lifetime, borrow, and thread-safety contract annotations.
* `testdata/` and `check_testdata.py`: Golden translation and verdict test suite.
* `specimens/`: Synthetic C++ regression specimens covering ownership,
  aliasing, and concurrency bug archetypes.
* `scan/`: Batch scripts (`scan.py`, `triage.py`, `delta.py`) for running
  `oxidizer` across a Chromium build directory and triaging findings.

## Building and Running

Requires Rust (`cargo`, `rustc`) and `libclang` (`LIBCLANG_PATH` if not in the
system library search path):

```bash
cargo build --release
./target/release/oxidizer path/to/file.cc --report report.json --emit-rust model.rs -- -std=c++20
```

## Security and Vulnerability Reporting

Eligibility for the [Google Open Source Software Vulnerability Rewards Program](https://bughunters.google.com/open-source-security) is determined by the [Google Open Source Software Vulnerability Reward Program Rules](https://bughunters.google.com/about/rules/open-source/google-open-source-software-vulnerability-reward-program-rules).

## License

Licensed under the [Apache License, Version 2.0](LICENSE).
