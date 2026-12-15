#!/bin/bash
# Usage: relink-variant.sh OUT bfd|lld|lld-order
# Relinks the saved final-candidate object; drops the ordered-link arguments
# that scripts/rustc-pgo added, according to the variant.
set -euo pipefail
save=${AITP_LINK_SAVE:?set AITP_LINK_SAVE to the directory save-link.sh wrote}; out=$1; v=$2
args=(); skip=0
while IFS= read -r a; do
  if ((skip)); then args+=("$out"); skip=0; continue; fi
  case $a in
    SAVED:*) args+=("$save/files/${a#SAVED:}"); continue ;;
    */release/deps/aitp-*.rcgu.o) args+=("$save/files/deps/$(basename "$a")"); continue ;;
    -o) args+=(-o); skip=1; continue ;;
  esac
  case $v:$a in
    bfd:-B*gcc-ld|bfd:-fuse-ld=lld) continue ;;
    bfd:*symbol-ordering*|lld:*symbol-ordering*) continue ;;
  esac
  args+=("$a")
done < "$save/args"
final=(); prev=""
for a in "${args[@]}"; do
  if [[ $prev == -L && $a == */rustc*/raw-dylibs ]]; then unset 'final[${#final[@]}-1]'; prev=""; continue; fi
  final+=("$a"); prev=$a
done
cc "${final[@]}"
