#!/usr/bin/env bash
# Download an Arena benchmark run's artifacts and aggregate its results.
#   scripts/gcp-arena-results.sh RUN_ID
set -euo pipefail
run=${1:?usage: gcp-arena-results.sh RUN_ID}
out=target/gcp/$run
rm -rf "$out"
gh run download "$run" -D "$out"
mkdir -p "$out/all-results"
shopt -s nullglob
files=("$out"/arena-large/_results/*.json
       "$out"/arena-mathlib/_results/*.json
       "$out"/arena-mathlib/mathlib/_results/*.json)
if [ ${#files[@]} -eq 0 ]; then
    echo "no results in the downloaded artifacts" >&2
    exit 1
fi
cp "${files[@]}" "$out/all-results/"
python3 scripts/parse-arena-results.py --results-dir "$out/all-results" \
    --out profiling/raw/arena-gcp-large.json
for f in "$out"/*/aitp-rev.txt; do
    echo "AITP  $(cat "$f")"
    break
done
for f in "$out"/*/arena-rev.txt; do
    echo "arena $(cat "$f")"
    break
done
ls -la "$out"
