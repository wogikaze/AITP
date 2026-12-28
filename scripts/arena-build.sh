#!/usr/bin/env bash
# Build AITP the way lean-kernel-arena does (profiling/aitp-arena-checkers):
# with the rustc on PATH (in the arena, its nix rustc), for the host target,
# and with PGO trained during the build. The profile is made by this very
# compiler from this very source, so it always fits: no LLVM version to
# match, no profile to keep fresh. Writes target/arena-build/aitp.
#
# Usage: scripts/arena-build.sh [--attribution|--stacks] [TRAINING_INPUT]
#
# Without TRAINING_INPUT the build exports Lean's Init module with the
# leanexport of $LEAN_TOOLCHAIN (default: the Lean of the arena's init test)
# and trains on that: the arena builds checkers before it builds any test.
# RUSTFLAGS (default -Ctarget-cpu=native, as the arena builds and runs on one
# machine, and -Crelocation-model=static: a non-PIE binary skips the startup
# self-relocation that faults in its data segment) apply to both builds.
# TARGET_CPU (e.g. emeraldrapids, the C4 VM) replaces native in the final build
# only: the training binary has to run here, the shipped one does not.
# PGO_REPEAT (default 3) trains on the input that many times. ARENA_DIR names the arena checkout whose
# nixpkgs supplies static glibc, when the build does not run inside one.
# Needs llvm-profdata of rustc's LLVM: the arena's nix shell has it, rustup
# has it in `rustup component add llvm-tools`.
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
cd "$root"
LEAN_TOOLCHAIN_DEFAULT=leanprover/lean4:v4.38.0-rc1
export RUSTFLAGS=${RUSTFLAGS--Ctarget-cpu=native -Crelocation-model=static}

host=$(rustc -vV | sed -n 's/^host: //p')
llvm=$(rustc -vV | sed -n 's/^LLVM version: //p')
profdata=$(rustc --print sysroot)/lib/rustlib/$host/bin/llvm-profdata
if [[ ! -x $profdata ]]; then
    profdata=$(command -v llvm-profdata) || {
        echo "arena-build: no llvm-profdata (run: rustup component add llvm-tools)" >&2
        exit 1
    }
fi
profdata_llvm=$("$profdata" --version | sed -n 's/.*LLVM version \([0-9][0-9.]*\).*/\1/p')
if [[ ${profdata_llvm%%.*} != "${llvm%%.*}" ]]; then
    echo "arena-build: llvm-profdata is LLVM $profdata_llvm, rustc is LLVM $llvm" >&2
    exit 1
fi

work=$(mktemp -d "${TMPDIR:-/tmp}/aitp-arena-build.XXXXXXXX")
trap 'rm -rf -- "$work"' EXIT

# Link glibc statically: a dynamic binary maps ld.so and libc.so into every
# run, about 1.3 MB more peak RSS on small inputs (more than musl takes). nix
# keeps libc.a in glibc's `static` output, which the arena's shell lacks:
# fetch it from the nixpkgs the arena locks ($ARENA_DIR, else the arena
# checkout this build runs in), and only if it is the C compiler's glibc.
arena=${ARENA_DIR:-}
if [[ -z $arena ]]; then
    dir=$root
    while [[ $dir != / ]]; do
        dir=$(dirname "$dir")
        if [[ -f $dir/lka.py && -f $dir/flake.lock ]]; then arena=$dir; break; fi
    done
fi
if [[ -z ${LEAN_TOOLCHAIN:-} && -n $arena ]]; then
    if [[ -f $arena/tests/lean-toolchain ]]; then
        LEAN_TOOLCHAIN=$(head -1 "$arena/tests/lean-toolchain" | tr -d '[:space:]')
    elif [[ -f $arena/tests/init.yaml ]]; then
        LEAN_TOOLCHAIN=$(sed -n 's/^[[:space:]]*lean_version:[[:space:]]*//p; s/^[[:space:]]*toolchain:[[:space:]]*//p' "$arena/tests/init.yaml" | head -1 | tr -d "\"'")
    fi
fi
LEAN_TOOLCHAIN=${LEAN_TOOLCHAIN:-$LEAN_TOOLCHAIN_DEFAULT}

link="dynamic glibc"
static_dir=
libc_a=$(cc -print-file-name=libc.a)
if [[ $libc_a == /* && -f $libc_a ]]; then
    static_dir=$(dirname "$libc_a")
else
    libc_store=$(dirname "$(dirname "$(cc -print-file-name=libc.so)")")
    if [[ -n $arena && -f $arena/flake.lock && $libc_store == /nix/store/* ]]; then
        rev=$(python3 -c 'import json, sys; print(json.load(open(sys.argv[1]))["nodes"]["nixpkgs"]["locked"]["rev"])' "$arena/flake.lock")
        static=$(nix build --no-link --print-out-paths "github:NixOS/nixpkgs/$rev#glibc.static" 2>/dev/null | head -1) || static=
        # /nix/store/HASH-glibc-V and /nix/store/HASH2-glibc-V-static
        if [[ -n $static && ${static#/nix/store/*-} == "${libc_store#/nix/store/*-}-static" ]]; then
            static_dir=$static/lib
        else
            link="dynamic glibc (no static glibc matching $libc_store from nixpkgs ${rev:0:7})"
        fi
    else
        link="dynamic glibc (no libc.a and no arena flake.lock to fetch it)"
    fi
fi
if [[ -n $static_dir ]]; then
    RUSTFLAGS="$RUSTFLAGS -Ctarget-feature=+crt-static -Clink-arg=-L$static_dir"
    link="static glibc"
    if [[ " $RUSTFLAGS " == *relocation-model=static* ]]; then
        # gcc links a static non-PIE binary with crtbeginT.o, whose constructor
        # registers .eh_frame with libgcc's unwinder; libgcc then reads all of
        # its 7,000+ FDEs to find the code range, about 400K instructions on
        # every run (a tiny test checks in less). crtbeginS.o, used for PIE and
        # dynamic binaries, registers nothing: the unwinder finds the frames
        # through PT_GNU_EH_FRAME and dl_iterate_phdr, which static glibc has.
        # gcc looks for start files in -B directories first.
        mkdir "$work/crt"
        ln -s "$(cc -print-file-name=crtbeginS.o)" "$work/crt/crtbeginT.o"
        ln -s "$(cc -print-file-name=crtendS.o)" "$work/crt/crtend.o"
        RUSTFLAGS="$RUSTFLAGS -Clink-arg=-B$work/crt"
        link="static non-PIE glibc"
    fi
fi

mode=arena
dest=$root/target/arena-build
features=()
if [[ ${1:-} == --attribution || ${1:-} == --stacks ]]; then
    mode=${1#--}
    shift
    if [[ $mode == attribution ]]; then
        dest=$root/target/profile-build
        features=(--features attribution)
    else
        dest=$root/target/stacks-build
    fi
    [[ $link == "static non-PIE glibc" ]] || { echo "attribution requires static non-PIE glibc" >&2; exit 1; }
    export CARGO_PROFILE_RELEASE_DEBUG=1 CARGO_PROFILE_RELEASE_STRIP=false
    RUSTFLAGS="$RUSTFLAGS -Cforce-frame-pointers=yes"
else
    export CARGO_PROFILE_RELEASE_STRIP=true
fi
# The C compiler whose glibc was picked above, whatever ~/.cargo/config.toml says.
linker_var=${host^^}
export "CARGO_TARGET_${linker_var//-/_}_LINKER=cc"
build=(cargo build "${features[@]}" --release --locked --bin aitp --target "$host" --target-dir "$dest")

input=${1:-}
if [[ -z $input ]]; then
    input=$work/init.ndjson
    lean_prefix=$(lean "+$LEAN_TOOLCHAIN" --print-prefix 2>/dev/null || lean --print-prefix)
    lean_bin=$lean_prefix/bin
    # leanexport finds Init through the `lean` on PATH: make it this one.
    PATH=$lean_bin:$PATH leanexport Init > "$input"
fi
[[ -s $input ]] || { echo "arena-build: empty training input $input" >&2; exit 1; }

# Atomic counters: the checker trains with its usual worker threads, and
# plain counters lose updates when threads race.
RUSTFLAGS="$RUSTFLAGS -Cprofile-generate=$work/raw -Cllvm-args=-instrprof-atomic-counter-update-all" \
    "${build[@]}"
# Only the training runs count.
rm -rf "$work/raw"
# The checker pulls work from a shared queue, so counts differ a little
# between runs and can flip inlining and layout decisions: summing several
# runs averages that scheduling noise out.
for run in $(seq "${PGO_REPEAT:-3}"); do
    # Train passes 1..2 with compacted/file-backed eviction + Tier-0/1 resets
    # enabled (matching `cslib`/`nse`, which dominate wall time), and pass 3
    # with one worker, which leaves the arena whole.
    if (( run <= 2 )); then
        AITP_COMPACT_FORCE=1 AITP_HC_HEAP=190000 LLVM_PROFILE_FILE="$work/raw/$run-%p-%m.profraw" "$dest/$host/release/aitp" "$input" >/dev/null || [[ $? == 1 ]]
    else
        AITP_THREADS=1 LLVM_PROFILE_FILE="$work/raw/$run-%p-%m.profraw" "$dest/$host/release/aitp" "$input" >/dev/null || [[ $? == 1 ]]
    fi
done
# Also train the single-threaded small-file reader + literal/eta/proj paths
# (Init alone only exercises the multi-threaded parallel_ndjson path).
for fix in "$root"/tests/spec-diff/fixtures/accept/{Literal,Eta,ProjQuot}*.ndjson; do
    [[ -f $fix ]] || continue
    LLVM_PROFILE_FILE="$work/raw/small-%p-%m.profraw" "$dest/$host/release/aitp" "$fix" >/dev/null || [[ $? == 1 ]]
done
"$profdata" merge -o "$work/aitp.profdata" "$work/raw"/*.profraw

if [[ -n ${TARGET_CPU:-} ]]; then
    [[ $RUSTFLAGS == *-Ctarget-cpu=native* ]] || { echo "arena-build: TARGET_CPU needs -Ctarget-cpu=native in RUSTFLAGS" >&2; exit 1; }
    export RUSTFLAGS=${RUSTFLAGS/-Ctarget-cpu=native/-Ctarget-cpu=$TARGET_CPU}
fi
# Unrolled loops cost more than they save here: the checker's are short, and
# its code does not fit the L1 instruction cache (0.8 % of the time on mathlib).
export RUSTFLAGS="$RUSTFLAGS -Cllvm-args=-unroll-threshold-default=0 -Cllvm-args=-unroll-runtime=false"
RUSTFLAGS="$RUSTFLAGS -Cprofile-use=$work/aitp.profdata" "${build[@]}" 2> >(tee "$work/build.log" >&2)
\cp -f "$dest/$host/release/aitp" "$dest/aitp"
# The profile comes from this source, so no function may lose its counts.
mismatched=$(grep -c 'hash mismatch' "$work/build.log" || true)
if [[ $link == static* ]] && grep -qa 'ld-linux' <(head -c 4096 "$dest/aitp"); then
    echo "arena-build: asked for static glibc, got a dynamic binary" >&2
    exit 1
fi
echo "arena-build: rustc $(rustc -vV | sed -n 's/^release: //p') (LLVM $llvm), $link, PGO trained on $(basename "$input"), $mismatched mismatched functions" >&2
(( mismatched == 0 )) || exit 1
# Keep the provenance beside the binary. The collector verifies its digest.
python3 - "$dest/aitp" "$mode" "$input" "$link" "$work" <<'PYMETA'
import hashlib, json, os, subprocess, sys
binary, mode, training, link, work = sys.argv[1:]
def digest(path):
    with open(path, 'rb') as f:
        return hashlib.file_digest(f, 'sha256').hexdigest()
metadata = dict(mode=mode, rustc=subprocess.check_output(['rustc', '-vV'], text=True),
                rustflags=os.environ['RUSTFLAGS'].replace(work, '<work>') + ' -Cprofile-use=<work>/aitp.profdata',
                link=link, pgo=True, training_sha256=digest(training),
                pgo_repeat=int(os.environ.get('PGO_REPEAT') or '3'), sha256=digest(binary))
with open(binary + '.json', 'w') as f:
    json.dump(metadata, f, indent=2)
PYMETA
