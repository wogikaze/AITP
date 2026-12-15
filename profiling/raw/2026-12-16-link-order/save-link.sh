#!/bin/bash
# Linker wrapper: saves the full link invocation (args + every input file that
# lives in a temporary directory) so the identical LTO object can be relinked
# later with other linkers/ordering, then links normally with `cc`.
# Use as CARGO_TARGET_X86_64_UNKNOWN_LINUX_MUSL_LINKER (experiment only).
save=${AITP_LINK_SAVE:?set AITP_LINK_SAVE to an empty directory for the saved link}
case " $* " in
*"/release/deps/aitp-"*)
  mkdir -p "$save/files"   # files are overwritten, never deleted
  : > "$save/args"
  for a in "$@"; do
    if [[ -f $a && ( $a == "${TMPDIR:-/tmp}"/rustc* || $a == *.rcgu.o ) ]]; then
      d="$save/files/$(basename "$(dirname "$a")")"; mkdir -p "$d"; cp "$a" "$d/"
      printf '%s\n' "SAVED:$(basename "$(dirname "$a")")/$(basename "$a")" >> "$save/args"
    else
      printf '%s\n' "$a" >> "$save/args"
    fi
  done
  ;;
esac
exec cc "$@"
