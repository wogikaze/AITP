#!/usr/bin/env bash
# Build AITP the way lean-kernel-arena does (profiling/aitp-arena-checkers):
# with the rustc on PATH (in the arena, its nix rustc), for the host target,
# and with PGO trained during the build. The profile is made by this very
# compiler from this very source, so it always fits: no LLVM version to
# match, no profile to keep fresh. Writes target/arena-build/aitp.
#
# Usage: scripts/arena-build.sh [TRAINING_INPUT]
#
# Without TRAINING_INPUT the build exports Lean's Init module with the
# leanexport of $LEAN_TOOLCHAIN (default: the Lean of the arena's init test)
# and trains on that: the arena builds checkers before it builds any test.
# RUSTFLAGS (default -Ctarget-cpu=native: the arena builds and runs on one
# machine) apply to both builds. Needs llvm-profdata of rustc's LLVM: the
# arena's nix shell has it, rustup has it in `rustup component add llvm-tools`.
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
cd "$root"
LEAN_TOOLCHAIN=${LEAN_TOOLCHAIN:-leanprover/lean4:v4.36.0}
export RUSTFLAGS=${RUSTFLAGS--Ctarget-cpu=native}

host=$(rustc -vV | sed -n 's/^host: //p')
llvm=$(rustc -vV | sed -n 's/^LLVM version: //p')
profdata=$(rustc --print sysroot)/lib/rustlib/$host/bin/llvm-profdata
if [[ ! -x $profdata ]]; then
    profdata=$(command -v llvm-profdata) || {
        echo "arena-build: no llvm-profdata (run: rustup component add llvm-tools)" >&2
        exit 1
    }
fi
profdata_llvm=$("$profdata" --version | sed -n 's/.*LLVM version \([0-9][0-9.]*\).*/\1/p')
if [[ ${profdata_llvm%%.*} != "${llvm%%.*}" ]]; then
    echo "arena-build: llvm-profdata is LLVM $profdata_llvm, rustc is LLVM $llvm" >&2
    exit 1
fi

dest=$root/target/arena-build
build=(cargo build --release --locked --bin aitp --target "$host" --target-dir "$dest")
work=$(mktemp -d "${TMPDIR:-/tmp}/aitp-arena-build.XXXXXXXX")
trap 'rm -rf -- "$work"' EXIT

input=${1:-}
if [[ -z $input ]]; then
    input=$work/init.ndjson
    lean_bin=$(lean "+$LEAN_TOOLCHAIN" --print-prefix)/bin
    # leanexport finds Init through the `lean` on PATH: make it this one.
    PATH=$lean_bin:$PATH leanexport Init > "$input"
fi
[[ -s $input ]] || { echo "arena-build: empty training input $input" >&2; exit 1; }

# Atomic counters: the checker trains with its usual worker threads, and
# plain counters lose updates when threads race.
RUSTFLAGS="$RUSTFLAGS -Cprofile-generate=$work/raw -Cllvm-args=-instrprof-atomic-counter-update-all" \
    "${build[@]}"
# Only the training run counts.
rm -rf "$work/raw"
# A rejected input (exit 1) still trains. Don't hide crashes.
LLVM_PROFILE_FILE="$work/raw/%p-%m.profraw" "$dest/$host/release/aitp" "$input" >/dev/null || [[ $? == 1 ]]
"$profdata" merge -o "$work/aitp.profdata" "$work/raw"/*.profraw

RUSTFLAGS="$RUSTFLAGS -Cprofile-use=$work/aitp.profdata" "${build[@]}" 2> >(tee "$work/build.log" >&2)
\cp -f "$dest/$host/release/aitp" "$dest/aitp"
# The profile comes from this source, so no function may lose its counts.
mismatched=$(grep -c 'hash mismatch' "$work/build.log" || true)
echo "arena-build: PGO trained on $(basename "$input"), rustc $(rustc -vV | sed -n 's/^release: //p') (LLVM $llvm), $mismatched mismatched functions" >&2
(( mismatched == 0 )) || exit 1
