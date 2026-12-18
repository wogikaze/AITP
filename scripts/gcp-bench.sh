#!/usr/bin/env bash
# Benchmark AITP against the other Lean Kernel Arena checkers on a quiet
# Compute Engine VM, the arena's way (lka.py's perf + GNU time measurement,
# every checker run on a test before the next test: scripts/arena-interleaved.py).
#
#   scripts/gcp-bench.sh create [--fresh]
#                                        create the VM (c4-standard-8, PMU on) from
#                                        the latest baked image, or with --fresh
#                                        (or without an image) from plain Ubuntu
#   scripts/gcp-bench.sh setup [ARENA_REV]
#                                        install the toolchains and the arena at
#                                        ARENA_REV (default: upstream master), build
#                                        the competitor checkers and the tests
#   scripts/gcp-bench.sh tests [GLOBS]   build more tests (e.g. mathlib)
#   scripts/gcp-bench.sh bake            install the GitHub Actions runner, save the
#                                        VM's disk as the image `.github/workflows/
#                                        bench.yml` starts from, and delete the VM
#   scripts/gcp-bench.sh run [REV] [-- ARGS]
#                                        build AITP at REV (default HEAD; any
#                                        local commit) and run arena-interleaved.py ARGS
#                                        (default: --exclude mathlib) against every
#                                        checker the image has, fetch the results to
#                                        target/gcp/<time>-<rev>/ and delete the VM
#   scripts/gcp-bench.sh ssh|stop|delete|status|perf|attach JOB
#
# Nothing runs between benchmarks: a VM made from the image deletes itself
# after GCP_MAX_RUN (default 8h) at the latest, and `run` deletes it when it
# ends. Only the image (the latest one of its family) is kept.
#
# Environment: GCP_PROJECT (default: gcloud's), GCP_ZONE (asia-northeast1-b),
# GCP_VM (aitp-bench), GCP_MACHINE (c4-standard-8), GCP_DISK_GB (200),
# GCP_MAX_RUN (8h), KEEP=1 (keep the VM after run), and CHECKERS /
# LARGE_TESTS for setup (see scripts/gcp-remote.sh).
set -euo pipefail

root=$(cd "$(dirname "$0")/.." && pwd)
vm=${GCP_VM:-aitp-bench}
zone=${GCP_ZONE:-asia-northeast1-b}
machine=${GCP_MACHINE:-c4-standard-8}
disk_gb=${GCP_DISK_GB:-200}
max_run=${GCP_MAX_RUN:-8h}
arena_url=https://github.com/leanprover/lean-kernel-arena
family=aitp-bench

gc() {
    if [[ -n ${GCP_PROJECT:-} ]]; then
        gcloud --project "$GCP_PROJECT" compute "$@"
    else
        gcloud compute "$@"
    fi
}
on_vm() { gc ssh "$vm" --zone "$zone" --quiet --command "$*"; }
vm_status() { gc instances describe "$vm" --zone "$zone" --format='value(status)' 2>/dev/null; }
have_image() { [[ -n $(gc images describe-from-family "$family" --format='value(name)' 2>/dev/null) ]]; }

# PMU (architectural events: instructions, cycles) for perf stat, as on the
# arena's runners; C4 needs Hyperdisk. The VM needs no Google API access.
create_vm() {
    local image=(--image-family "$family") action=DELETE
    if [[ ${1:-} == --fresh ]] || ! have_image; then
        # A setup VM is kept (stopped) until baked
        image=(--image-family ubuntu-2204-lts --image-project ubuntu-os-cloud) action=STOP
    fi
    gc instances create "$vm" --zone "$zone" \
        --machine-type "$machine" \
        --performance-monitoring-unit architectural \
        "${image[@]}" \
        --boot-disk-size "${disk_gb}GB" --boot-disk-type hyperdisk-balanced \
        --no-service-account --no-scopes \
        --max-run-duration "$max_run" --instance-termination-action "$action"
    wait_ssh
}

wait_ssh() {
    local i
    for i in $(seq 30); do
        on_vm true 2>/dev/null && return 0
        sleep 10
    done
    echo "VM $vm does not answer ssh" >&2
    return 1
}

ensure_running() {
    case $(vm_status) in
    RUNNING) wait_ssh ;;
    "") create_vm ;;
    *) gc instances start "$vm" --zone "$zone"; wait_ssh ;;
    esac
}

push_remote() { gc scp --zone "$zone" --quiet "$root/scripts/gcp-remote.sh" "$vm:gcp-remote.sh"; }

# Start a remote job detached from this ssh session, then follow its log
# until it ends; it survives a dropped connection (rerun `attach JOB`).
remote_job() {
    local job=$1
    shift
    local env=""
    [[ -n ${CHECKERS:-} ]] && env+="CHECKERS='$CHECKERS' "
    [[ -n ${LARGE_TESTS:-} ]] && env+="LARGE_TESTS='$LARGE_TESTS' "
    on_vm "rm -f $job.status; : > $job.log; setsid nohup bash -c \"${env}bash gcp-remote.sh $(printf '%q ' "$@"); echo \\\$? > $job.status\" >> $job.log 2>&1 < /dev/null &"
    attach "$job"
}

attach() {
    local job=$1
    # tail exits when the job writes its status (tail --pid on a watcher loop)
    on_vm "while [ ! -e $job.status ]; do sleep 5; done & w=\$!; tail -n +1 -f $job.log --pid=\$w; exit \$(cat $job.status)"
}

cmd=${1:-}
shift || true
case $cmd in
create) create_vm "$@" ;;
setup)
    ensure_running
    push_remote
    # The site is built from master: its checker versions and tests
    arena_rev=${1:-$(git ls-remote "$arena_url" refs/heads/master | cut -f1)}
    echo "arena at $arena_rev"
    remote_job setup setup "$arena_rev"
    ;;
tests)
    ensure_running
    push_remote
    remote_job tests tests "$@"
    ;;
bake)
    ensure_running
    push_remote
    remote_job runner runner
    # A smaller image: the Lean projects the tests were exported from and the
    # export cache (`tests` rebuilds them), then free the blocks for the image.
    on_vm 'rm -f ~/*.status ~/*.log ~/aitp.bundle ~/results.tgz ~/slean-build.sh
        rm -rf ~/lean-kernel-arena/_results ~/lean-kernel-arena/_build/tests/work ~/.cache/lean-kernel-arena
        sudo fstrim -a; df -h /'
    gc instances stop "$vm" --zone "$zone"
    old=$(gc images list --filter="family=$family" --format='value(name)')
    image=$family-$(date +%Y%m%d-%H%M%S)
    gc images create "$image" --family "$family" --source-disk "$vm" --source-disk-zone "$zone" \
        --storage-location "${zone%-*}"
    gc instances delete "$vm" --zone "$zone" --quiet
    for i in $old; do gc images delete "$i" --quiet; done
    echo "baked $image"
    ;;
run)
    rev=HEAD
    if [[ $# -gt 0 && $1 != -- ]]; then rev=$1; shift; fi
    [[ ${1:-} == -- ]] && shift
    [[ $# -gt 0 ]] || set -- --exclude mathlib
    rev=$(git -C "$root" rev-parse "$rev^{commit}")
    ensure_running
    [[ -n ${KEEP:-} ]] || trap 'gc instances delete "$vm" --zone "$zone" --quiet' EXIT
    push_remote
    # The repository is private, so the VM gets the commit from here
    bundle=$(mktemp -d)/aitp.bundle
    git -C "$root" tag -f gcp-bench "$rev" >/dev/null
    git -C "$root" bundle create -q "$bundle" refs/tags/gcp-bench
    git -C "$root" tag -d gcp-bench >/dev/null
    gc scp --zone "$zone" --quiet "$bundle" "$vm:aitp.bundle"
    rm -r "$(dirname "$bundle")"
    status=0
    remote_job run run "$rev" "$@" || status=$?
    out=$root/target/gcp/$(date +%Y%m%d-%H%M%S)-${rev:0:7}
    mkdir -p "$out"
    gc scp --zone "$zone" --quiet "$vm:results.tgz" "$vm:run.log" "$out/"
    tar -xzf "$out/results.tgz" -C "$out"
    echo "results: $out/_results  (python3 scripts/parse-arena-results.py --results-dir $out/_results)"
    exit "$status"
    ;;
attach) attach "${1:?attach setup|run}" ;;
perf) ensure_running; push_remote; on_vm bash gcp-remote.sh perf ;;
ssh) ensure_running; gc ssh "$vm" --zone "$zone" -- "$@" ;;
stop) gc instances stop "$vm" --zone "$zone" ;;
delete) gc instances delete "$vm" --zone "$zone" --quiet ;;
status) vm_status ;;
*)
    sed -n '2,/^set -euo/p' "$0" | sed '$d; s/^# \{0,1\}//'
    exit 2
    ;;
esac
