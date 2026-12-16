#!/usr/bin/env bash
# Pack code used by short runs together to reduce executable page faults.
# Usage: scripts/layout-build.sh [OUT [TRAINING_INPUT...]]
# Requires Linux, rustup's llvm-tools component, Python 3 and binutils.
# AITP_LAYOUT_SAMPLES controls optional perf rounds per input (0 disables).
set -euo pipefail
out=${1:-target/layout/aitp}
if (($#)); then shift; fi
root=$(cd "$(dirname "$0")/.." && pwd)
inputs=("$@")
if ((${#inputs[@]} == 0)); then inputs=("$root"/tests/fixtures/*.ndjson); fi
for input in "${inputs[@]}"; do
    [[ -f $input && -r $input ]] || { echo "Cannot read training input: $input" >&2; exit 1; }
done
samples=${AITP_LAYOUT_SAMPLES:-30}
[[ $samples =~ ^[0-9]+$ ]] || { echo 'Expected a nonnegative AITP_LAYOUT_SAMPLES' >&2; exit 1; }
host=$(rustc -vV | awk '/^host:/ {print $2}')
tools=$(rustc --print sysroot)/lib/rustlib/$host/bin
[[ -x $tools/llvm-profdata ]] || { echo 'Run: rustup component add llvm-tools' >&2; exit 1; }
[[ -x $tools/gcc-ld/ld.lld ]] || { echo 'Missing bundled lld' >&2; exit 1; }
work=$(mktemp -d "${TMPDIR:-/tmp}/aitp-layout-build.XXXXXXXX")
work=$(cd "$work" && pwd)
trap 'rm -rf -- "$work"' EXIT
# Cargo resolves the musl compiler wrappers relative to the repository.
target=x86_64-unknown-linux-musl
build() { (cd "$root" && cargo rustc --release --locked --target "$target" --bin aitp "$@"); }
# An invalid proof (exit 1) is also useful training data. Don't hide crashes.
train() { "$@" >/dev/null || [[ $? == 1 ]]; }

RUSTFLAGS="-C relocation-model=static -Cprofile-generate=$work/raw" build --target-dir "$work/gen"
for input in "${inputs[@]}"; do
    LLVM_PROFILE_FILE="$work/raw/%p.profraw" train "$work/gen/$target/release/aitp" "$input"
done
"$tools/llvm-profdata" merge --text -o "$work/profile.txt" "$work/raw"/*.profraw
python3 "$root/scripts/layout-order.py" executed "$work/profile.txt" > "$work/executed.txt"

# Instrumentation doesn't cover the precompiled runtime or allocator. Optionally
# sample those functions on the same inputs, without passing PGO to the optimizer.
export CARGO_PROFILE_RELEASE_STRIP=false
build --target-dir "$work/ref"
ref=$work/ref/$target/release/aitp
lists=("$work/executed.txt")
if [[ $samples -gt 0 ]] && perf record -q -e cpu-clock -o "$work/probe.data" true >/dev/null 2>&1; then
    for ((i=0; i<samples; i++)); do
        for input in "${inputs[@]}"; do
            train perf record -q -e cpu-clock -c 20000 -o "$work/samples.data" "$ref" "$input" 2>"$work/perf.log"
            perf script -i "$work/samples.data" -F ip,sym --no-demangle \
                | awk 'NF >= 2 && $2 !~ /^\[/ {print $2}' >> "$work/sampled.txt"
        done
    done
    lists+=("$work/sampled.txt")
fi
python3 "$root/scripts/layout-order.py" order "$ref" "${lists[@]}" > "$work/order.txt"
build --target-dir "$work/ref" -- -C "link-arg=-B$tools/gcc-ld" -C link-arg=-fuse-ld=lld \
    -C "link-arg=-Wl,--symbol-ordering-file=$work/order.txt" -C link-arg=-Wl,--no-warn-symbol-ordering
mkdir -p "$(dirname "$out")"
objcopy --strip-all "$ref" "$out"
echo "layout: wrote $out" >&2
