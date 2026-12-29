#!/usr/bin/env bash
# The Arena runner's memory state, on the VM. There a run of mathlib starts
# with 16 GB of memory of which about 2.3 GB are free and 11.8 GB hold other
# files, and with the input not in the page cache, on a disk that is not the
# limit (stderr of pluplu and orleans in the Arena's results.json).
#
#   scripts/arena-mem.sh setup [TEST]      RAM disk with TEST.ndjson (mathlib), and
#                                          a process holding the memory the runner lacks
#   scripts/arena-mem.sh run REPEAT CMD... each CMD is run on the input REPEAT times in
#                                          turn; `{}` in CMD is the input, else it is appended
#   scripts/arena-mem.sh teardown
#
# Before each run the input leaves the page cache and the other files are read
# again. Prints wall, user, sys (s), max RSS (KiB), major and minor faults,
# voluntary and involuntary context switches, pages scanned for reclaim
# by the kernel thread and by the waiting threads, and free / cached MB at start.
# Env: ARENA_FREE_MB (2300), ARENA_CACHE_MB (11800), TESTS (~/lean-kernel-arena/_build/tests).
set -euo pipefail
free=${ARENA_FREE_MB:-2300}; cache=${ARENA_CACHE_MB:-11800}
tests=${TESTS:-$HOME/lean-kernel-arena/_build/tests}
ram=/mnt/arena-ram; state=/tmp/arena-mem
evict() { python3 -c 'import os,sys
for p in sys.argv[1:]:
    fd=os.open(p,os.O_RDONLY); os.posix_fadvise(fd,0,0,os.POSIX_FADV_DONTNEED); os.close(fd)' "$@"; }
mem() { awk -v k="$1" '$1 == k":" { print int($2 / 1024) }' /proc/meminfo; }
case ${1:-} in
setup)
    test=${2:-mathlib}; src=$tests/$test.ndjson
    size_kb=$(( ($(stat -c %s "$src") / 1024 / 1024 + 600) * 1024 ))
    sudo modprobe brd rd_nr=1 rd_size=$size_kb
    sudo mkfs.ext4 -q -m 0 /dev/ram0
    sudo mkdir -p $ram; sudo mount /dev/ram0 $ram; sudo chown "$USER" $ram
    cp "$src" $ram/; sync
    mkdir -p $state; echo "$test" > $state/test
    # The other files: every other test, then as much of the input's copy on
    # the disk as fills the rest.
    : > $state/fill
    for f in "$tests"/*.ndjson; do [[ $f == "$src" ]] || echo "$f" >> $state/fill; done
    sudo sh -c 'echo 3 > /proc/sys/vm/drop_caches'
    # Hold what the runner does not have: all but its free memory and its
    # page cache.
    hold=$(( $(mem MemAvailable) - free - cache ))
    nohup python3 -c 'import sys,time
n=int(sys.argv[1])<<20; b=bytearray(n); v=memoryview(b)
for i in range(0,n,4096): v[i]=1
open(sys.argv[2],"w").write("ok"); time.sleep(10**9)' "$hold" $state/held > /dev/null 2>&1 &
    echo $! > $state/pid
    while [[ ! -e $state/held ]]; do sleep 0.2; done
    echo "held $hold MB; available now $(mem MemAvailable) MB"
    ;;
run)
    rep=$2; shift 2
    input=$ram/$(cat $state/test).ndjson
    for r in $(seq "$rep"); do for cmd in "$@"; do
        evict "$input"
        # Other files in the cache until the free memory is the runner's.
        xargs cat < $state/fill > /dev/null
        over=$(( $(mem MemFree) - free ))
        if (( over > 0 )); then head -c "${over}M" "$tests/$(cat $state/test).ndjson" > /dev/null; fi
        f0=$(mem MemFree); c0=$(mem Cached)
        v0=$(awk '/^pgscan_kswapd|^pgscan_direct /{print $2}' /proc/vmstat | paste -sd' ')
        if [[ $cmd == *"{}"* ]]; then full=${cmd//\{\}/$input}; else full="$cmd $input"; fi
        rc=0
        /usr/bin/time -f '%e %U %S %M maj %F min %R wait %w pre %c' -o $state/time bash -c "$full" > $state/out 2>&1 || rc=$?
        v1=$(awk '/^pgscan_kswapd|^pgscan_direct /{print $2}' /proc/vmstat | paste -sd' ')
        echo "$cmd | rc $rc | $(tail -1 $state/time) | scan $(paste -d' ' <(echo "$v0" | tr ' ' '\n') <(echo "$v1" | tr ' ' '\n') | awk '{printf "%d ", $2 - $1}')| free $f0 cached $c0"
    done; done
    ;;
teardown)
    [[ -e $state/pid ]] && kill "$(cat $state/pid)" 2>/dev/null || true
    sudo umount $ram 2>/dev/null || true
    sudo rmmod brd 2>/dev/null || true
    rm -rf $state
    ;;
*) sed -n '2,17p' "$0"; exit 2 ;;
esac
