#!/usr/bin/env bash
# On the VM: instructions / wall / RSS of one binary per AITP_HC_HEAP value.
#   scripts/heap-sweep.sh BIN "TESTS" "HEAPS (empty = default)"
set -euo pipefail
bin=$1; tests=$2; heaps=$3
zone=${GCP_ZONE:-asia-northeast2-a}; vm=${GCP_VM:-aitp-all}
gcloud compute scp --zone "$zone" --quiet "$bin" "$vm:/tmp/sweep.bin" >/dev/null
gcloud compute ssh "$vm" --zone "$zone" --quiet --command "
chmod +x /tmp/sweep.bin
for t in $tests; do for h in $heaps; do
  [ \$h = d ] && h=
  f=\$HOME/lean-kernel-arena/_build/tests/\$t.ndjson
  AITP_HC_HEAP=\$h perf stat -x, -e instructions:u -o /tmp/ps /tmp/sweep.bin \$f >/dev/null
  AITP_HC_HEAP=\$h /usr/bin/time -f '%e %M' -o /tmp/tt /tmp/sweep.bin \$f >/dev/null
  echo \$t heap=\${h:-default} \$(cut -d, -f1 /tmp/ps|grep -E '^[0-9]+\$') \$(cat /tmp/tt)
done; done"
