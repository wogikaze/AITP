#!/usr/bin/env bash
# Usage: gen-tree.sh N... (run in tree/)
set -euo pipefail
export ELAN_TOOLCHAIN=leanprover/lean4:v4.34.1
exp=/home/wogikaze/wgkz/lean-kernel-arena/_build/lean4export/leanprover_lean4_v4.34.1/.lake/build/bin/lean4export
for n; do
  [[ -s tree$n.ndjson ]] && continue
  lean -o Tree$n.olean Tree$n.lean > Tree$n.lean.log 2>&1
  LEAN_PATH=$PWD "$exp" Tree$n -- kernel_repeated_subproblem > tree$n.ndjson
  echo "tree$n done $(wc -c < tree$n.ndjson)"
done
