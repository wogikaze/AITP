#!/usr/bin/env bash
# Usage: measure.sh BASE TRIAL DATA LOGDIR [DATASET ...]
set -euo pipefail
base=$(realpath "$1"); trial=$(realpath "$2"); data=$(realpath "$3"); log=$4; shift 4
if (($# == 0)); then set -- init std cedar mathlib; fi
mkdir -p "$log"
export LC_ALL=C AITP_THREADS=${AITP_THREADS:-4}
reps=${REPS:-3}
run() {
    local bin=$1 label=$2 name=$3 rep=$4 prefix=$log/$3.$4.$2
    /usr/bin/time -v -o "$prefix.time" \
        perf stat -x ';' -o "$prefix.perf" -e instructions:u -- \
        "$bin" "$data/$name.ndjson" > "$prefix.out" 2> "$prefix.err"
    awk -F';' '$3 == "instructions:u" && $1 ~ /^[0-9]+$/ {print $1, $5; found=1} END {if (!found) exit 1}' "$prefix.perf" > "$prefix.count"
    read -r ins running < "$prefix.count"
    wall=$(awk '/Elapsed \(wall clock\)/ {print $NF}' "$prefix.time")
    rss=$(awk '/Maximum resident set size/ {print $NF}' "$prefix.time")
    printf '%s\t%s\t%s\t%s\t%s\t%s\t%s\n' "$name" "$rep" "$label" "$ins" "$running" "$wall" "$rss" >> "$log/runs.tsv"
}
printf 'dataset\trep\tvariant\tinstructions_user\tperf_running_pct\twall_hms\trss_kib\n' > "$log/runs.tsv"
for name; do
    for ((rep=1; rep<=reps; rep++)); do
        if ((rep % 2)); then
            run "$base" base "$name" "$rep"
            run "$trial" trial "$name" "$rep"
        else
            run "$trial" trial "$name" "$rep"
            run "$base" base "$name" "$rep"
        fi
        cmp "$log/$name.$rep.base.out" "$log/$name.$rep.trial.out"
        cmp "$log/$name.$rep.base.err" "$log/$name.$rep.trial.err"
    done
done
