#!/usr/bin/env bash
# Build AITP guided by an LLVM profile (PGO). The ordinary `cargo build
# --release` is unchanged; this script only adds -Cprofile-use to one build.
# Usage: scripts/pgo-build.sh OUT TRAINING_INPUT...
#
# Train on representative exports that are not benchmark inputs. A good
# corpus is the Lean library itself, exported with lean4export:
#   PATH=$TOOLCHAIN/bin:$PATH LEAN_PATH=$TOOLCHAIN/lib/lean lean4export Lean > lean.ndjson
# Requires Linux and rustup's llvm-tools component.
# FLAGS adds rustc flags to both builds (a profile only fits a build with the
# same flags, e.g. the same -Ctarget-cpu).
set -euo pipefail
(($# >= 2)) || { echo "Usage: $0 OUT TRAINING_INPUT..." >&2; exit 2; }
out=$1; shift
root=$(cd "$(dirname "$0")/.." && pwd)
for input in "$@"; do
    [[ -f $input && -r $input ]] || { echo "Cannot read training input: $input" >&2; exit 1; }
done
host=$(rustc -vV | awk '/^host:/ {print $2}')
profdata=$(rustc --print sysroot)/lib/rustlib/$host/bin/llvm-profdata
[[ -x $profdata ]] || { echo 'Run: rustup component add llvm-tools' >&2; exit 1; }
work=$(mktemp -d "${TMPDIR:-/tmp}/aitp-pgo-build.XXXXXXXX")
work=$(cd "$work" && pwd)
trap 'rm -rf -- "$work"' EXIT
flags=${FLAGS:-}
target=x86_64-unknown-linux-musl
build() { (cd "$root" && cargo build --release --locked --target "$target" --bin aitp "$@"); }

# Atomic counters: the checker trains with its usual worker threads, and
# plain counters lose updates when threads race.
RUSTFLAGS="$flags -Cprofile-generate=$work/raw -Cllvm-args=-instrprof-atomic-counter-update-all" \
    build --target-dir "$work/gen"
# Build scripts also write profiles while compiling; only training runs count.
rm -rf "$work/raw"
for input in "$@"; do
    # A rejected input (exit 1) still trains. Don't hide crashes.
    LLVM_PROFILE_FILE="$work/raw/%p-%m.profraw" "$work/gen/$target/release/aitp" "$input" >/dev/null \
        || [[ $? == 1 ]]
done
"$profdata" merge -o "$work/merged.profdata" "$work/raw"/*.profraw
RUSTFLAGS="$flags -Cprofile-use=$work/merged.profdata" build --target-dir "$work/use"
mkdir -p "$(dirname "$out")"
cp "$work/use/$target/release/aitp" "$out"
echo "pgo: wrote $out" >&2
