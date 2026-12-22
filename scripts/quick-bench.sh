#!/usr/bin/env bash
# Quick A/B on the VM: ship prebuilt binaries, run them on the arena's NDJSON.
#   scripts/quick-bench.sh "BIN1 BIN2 ..." "TEST1 TEST2 ..." [REPEAT]
# Prints instructions:u, wall (s) and max RSS (MiB) per binary and test.
# Env: GCP_ZONE (asia-northeast2-a), GCP_VM (aitp-all).
set -euo pipefail
bins=$1; tests=${2:-"init con-leche cedar"}; rep=${3:-3}
zone=${GCP_ZONE:-asia-northeast2-a}; vm=${GCP_VM:-aitp-all}
i=0; names=()
for b in $bins; do
    gcloud compute scp --zone "$zone" --quiet "$b" "$vm:/tmp/qb$i" >/dev/null
    names+=("/tmp/qb$i"); i=$((i + 1))
done
gcloud compute ssh "$vm" --zone "$zone" --quiet --command "
chmod +x ${names[*]}
for t in $tests; do for b in ${names[*]}; do for r in \$(seq $rep); do
  f=\$HOME/lean-kernel-arena/_build/tests/\$t.ndjson
  perf stat -x, -e instructions:u -o /tmp/ps \$b \$f >/dev/null 2>/tmp/tv; 
  /usr/bin/time -f '%e %M' -o /tmp/tt \$b \$f >/dev/null 2>&1
  echo \$t \$b \$(cut -d, -f1 /tmp/ps | grep -E '^[0-9]+\$') \$(cat /tmp/tt)
done; done; done"
