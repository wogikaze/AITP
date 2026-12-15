#!/usr/bin/env bash
# Build AITP guided by an LLVM profile (PGO), trained on the given exports.
# Usage: scripts/pgo-build.sh OUT TRAINING_INPUT...
#        scripts/pgo-build.sh --update TRAINING_INPUT...
#
# With --update, the profile replaces the committed pgo/aitp.profdata that
# every optimized `cargo build` uses (scripts/rustc-pgo); refresh it after
# changing hot kernel code, with the arena's init.ndjson as the input.
# Requires Linux and rustup's llvm-tools component.
# FLAGS replaces the rustc flags of both builds (default -Ctarget-cpu=native,
# as .cargo/config.toml; a profile only fits a build with the same flags).
set -euo pipefail
(($# >= 2)) || { echo "Usage: $0 OUT|--update TRAINING_INPUT..." >&2; exit 2; }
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
flags=${FLAGS--Ctarget-cpu=native}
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
if [[ $out == --update ]]; then
    mkdir -p "$root/pgo"
    cp "$work/merged.profdata" "$root/pgo/aitp.profdata"
    rustc -vV | sed -n 's/^LLVM version: //p' > "$root/pgo/llvm-version"
    echo "pgo: updated $root/pgo/aitp.profdata" >&2
    exit 0
fi
RUSTFLAGS="$flags -Cprofile-use=$work/merged.profdata" build --target-dir "$work/use"
mkdir -p "$(dirname "$out")"
cp "$work/use/$target/release/aitp" "$out"
echo "pgo: wrote $out" >&2
