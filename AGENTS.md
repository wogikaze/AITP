# Repository Guidelines

## Git Workflow
- Whenever a task that modifies repository files is finished and verified, always stage, commit with a concise descriptive message, and push to the remote (`origin`) without waiting to be asked.
- Remove any temporary build directories or profile artifacts (e.g., `target/fp-build`, `/tmp/*.prof`) before committing.

## Verification & Profiling (AITP)
- Before committing kernel or scheduler changes, verify with:
  - `cargo test` and `cargo test --features profile` (0 warnings)
  - `python3 scripts/run-arena.py target/arena --no-large --skip 'bad/perf/ite-taken-branch-bad*'` (0 false accepts on `bad/`, 0 regressions on `good/`)
- Measure performance using repeated external wall-clock & RSS runs (`/usr/bin/time -v`), not single internal timer samples.
- Release builds use the committed PGO profile `pgo/aitp.profdata` (via `scripts/rustc-pgo`). After changing hot kernel code, refresh it with `scripts/pgo-build.sh --update ../lean-kernel-arena/_build/tests/init.ndjson` and commit it with the change; compare instruction counts only between builds with equally fresh profiles.
- When using `AITP_PROFILE` (SIGPROF), always build with `RUSTFLAGS="-C force-frame-pointers=yes"` into a separate `--target-dir` (binaries without frame pointers can segfault under SIGPROF).
