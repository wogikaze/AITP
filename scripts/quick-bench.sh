#!/usr/bin/env bash
# Quick A/B on the VM: ship prebuilt binaries, run them on the arena's NDJSON.
#   scripts/quick-bench.sh "BIN1 @slean ..." "TEST1 TEST2 ..." [REPEAT]
# A plain name is a local binary to upload; @NAME is a competitor registered on
# the VM (~/competitors/NAME/run, see scripts/competitors.sh), never rebuilt.
# Prints test, binary, exit code, instructions:u, wall (s) and max RSS (KiB),
# all three from the same run; binaries alternate within each repeat.
# Env: GCP_ZONE (asia-northeast2-a), GCP_VM (aitp-all).
set -euo pipefail
bins=$1; tests=${2:-"init con-leche cedar"}; rep=${3:-3}
zone=${GCP_ZONE:-asia-northeast2-a}; vm=${GCP_VM:-aitp-all}
dir=qb-$(date +%s)-$$
gcloud compute ssh "$vm" --zone "$zone" --quiet --command "mkdir $dir"
i=0; cmds=()
for b in $bins; do
    if [[ $b == @* ]]; then
        cmds+=("${b#@}=competitors/${b#@}/run")
    else
        gcloud compute scp --zone "$zone" --quiet "$b" "$vm:$dir/$i" >/dev/null
        cmds+=("$b=$dir/$i"); i=$((i + 1))
    fi
done
gcloud compute ssh "$vm" --zone "$zone" --quiet --command "
export LC_ALL=C
trap 'rm -rf ~/$dir' EXIT
chmod +x $dir/* 2>/dev/null
for t in $tests; do
  f=\$HOME/lean-kernel-arena/_build/tests/\$t.ndjson
  cat \$f >/dev/null
  for r in \$(seq $rep); do for c in ${cmds[*]}; do
    rc=0
    perf stat -x, -e instructions:u -o $dir/ps /usr/bin/time -v -o $dir/tt ~/\${c#*=} \$f >/dev/null 2>&1 || rc=\$?
    echo \$t \${c%%=*} \$rc \$(grep instructions $dir/ps | cut -d, -f1) \$(awk '
      /Elapsed/ {
        n = split(\$NF, t, /:/)
        seconds = t[n] + 60*t[n-1] + (n == 3 ? 3600*t[1] : 0)
      }
      /Maximum resident/ { rss = \$NF }
      END { printf \"%.2f %s\", seconds, rss }
    ' $dir/tt)
  done; done
done"
