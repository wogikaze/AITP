#!/usr/bin/env bash
# The VM side of scripts/gcp-bench.sh; it copies this script to the VM and runs it there.
#
#   gcp-remote.sh setup ARENA_REV     install nix, rustup and the arena at ARENA_REV,
#                                     build the competitor checkers and the tests
#   gcp-remote.sh tests [GLOBS]       build these tests (default: as setup)
#   gcp-remote.sh runner              install the GitHub Actions runner; a VM made
#                                     from the image runs one job with the JIT
#                                     config in its `jitconfig` metadata
#   gcp-remote.sh run AITP_REV [ARGS] build AITP at AITP_REV (sent as ~/aitp.bundle)
#                                     as the arena does and run
#                                     scripts/arena-interleaved.py ARGS
#
# Environment: CHECKERS (competitors to build at setup), LARGE_TESTS (large
# tests to build besides the small ones; mathlib only when named here).
set -euo pipefail

arena=$HOME/lean-kernel-arena
aitp=$HOME/AITP
arena_url=https://github.com/leanprover/lean-kernel-arena
# The competitors that are best in some field of the site, or new fast ones;
# leck-kernel (like aitp4) uses 4 threads.
CHECKERS=${CHECKERS:-gruszka nano-lean nanoda slean sieve leck-kernel}
LARGE_TESTS=${LARGE_TESTS:-init-prelude reachability init std cedar con-leche navier-stokes-euler cslib}
# rustup toolchain for AITP: its LLVM must be the one that made the committed
# PGO profile (pgo/llvm-version), or scripts/rustc-pgo silently builds without it.
AITP_TOOLCHAIN=${AITP_TOOLCHAIN:-1.90.0}

load_nix() {
    # shellcheck disable=SC1091
    . /nix/var/nix/profiles/default/etc/profile.d/nix-daemon.sh
}
# The arena's own environment (its CI runs every lka.py step in it)
in_arena() { (cd "$arena" && nix develop -c "$@"); }

setup() {
    local arena_rev=$1
    sudo apt-get update -qq
    sudo DEBIAN_FRONTEND=noninteractive apt-get install -y -qq git curl build-essential time zstd
    # The arena's runners count user-space instructions (perf_event_paranoid=2);
    # Ubuntu's default (4) forbids perf for users entirely.
    echo 'kernel.perf_event_paranoid = 2' | sudo tee /etc/sysctl.d/90-perf.conf >/dev/null
    sudo sysctl -q -p /etc/sysctl.d/90-perf.conf

    if [[ ! -e /nix/var/nix/profiles/default/etc/profile.d/nix-daemon.sh ]]; then
        curl -fsSL https://nixos.org/nix/install | sh -s -- --daemon --yes
    fi
    if ! grep -q flakes /etc/nix/nix.conf; then
        echo 'experimental-features = nix-command flakes' | sudo tee -a /etc/nix/nix.conf >/dev/null
        sudo systemctl restart nix-daemon
    fi
    load_nix

    # AITP builds a static musl binary (.cargo/config.toml), which needs
    # rustup's musl standard library; the arena's nix rustc has none.
    if [[ ! -x $HOME/.cargo/bin/rustup ]]; then
        curl -fsSL https://sh.rustup.rs | sh -s -- -y --profile minimal
    fi
    "$HOME/.cargo/bin/rustup" toolchain install --profile minimal "$AITP_TOOLCHAIN" \
        --target x86_64-unknown-linux-musl

    [[ -d $arena ]] || git clone -q "$arena_url" "$arena"
    git -C "$arena" fetch -q origin
    git -C "$arena" checkout -q --detach "$arena_rev"
    # AITP's repository is private: gcp-bench.sh sends commits as a bundle
    # into this repository, and lka.py fetches the checker from it by hash.
    if [[ ! -d $aitp ]]; then
        git init -q "$aitp"
        git -C "$aitp" config uploadpack.allowAnySHA1InWant true
    fi

    in_arena true
    # Tests first: slean_fallback trains on the init and std exports
    build_tests
    local c failed=()
    for c in $CHECKERS; do
        in_arena ./lka.py build-checker "$c" || { [[ $c == slean ]] && slean_fallback; } || failed+=("$c")
    done
    echo "== setup done (checker builds failed: ${failed[*]:-none})"
    perf_check
}

# The small tests (what the arena's pull-request CI builds), then the large
# ones; exports at pinned revisions are cached across rebuilds.
build_tests() {
    load_nix
    if [[ $# -gt 0 ]]; then
        in_arena ./lka.py build-test --cache "$@"
        return
    fi
    in_arena ./lka.py build-test --cache --skip-ci
    # shellcheck disable=SC2086
    in_arena ./lka.py build-test --cache $LARGE_TESTS
}

# slean's build downloads its PGO training inputs, the init and std exports,
# from a release of its repository, which is gone (404). Train on the
# arena's own exports instead, otherwise as its recipe does.
slean_fallback() {
    local src=$arena/_build/checkers/slean/src tests=$arena/_build/tests
    [[ -d $src && -f $tests/init.ndjson && -f $tests/std.ndjson ]] || return 1
    echo "== slean: training PGO on the local init and std exports"
    in_arena python3 -c 'import yaml; print(yaml.safe_load(open("checkers/slean.yaml"))["build"])' |
        sed -e '/curl /d' -e '/sha256sum/d' -e '/gzip -dc/d' > "$HOME/slean-build.sh"
    ln -sf "$tests/init.ndjson" "$src/init.ndjson"
    ln -sf "$tests/std.ndjson" "$src/std.ndjson"
    in_arena bash -c "cd '$src' && bash -eu '$HOME/slean-build.sh'"
}

perf_check() {
    load_nix
    echo "== perf"
    in_arena perf stat -e instructions:u -- true 2>&1 | grep -E 'instructions|not supported' || true
    lscpu | grep -E 'Model name|^CPU\(s\)'
}

run() {
    local rev=$1
    shift
    load_nix
    git -C "$aitp" fetch -q "$HOME/aitp.bundle" "+refs/*:refs/bench/*"
    git -C "$aitp" checkout -q --detach "$rev"
    local c
    for c in aitp aitp4; do
        sed -e "s/^rev: .*/rev: $rev/" -e "s|^url: .*|url: $aitp|" "$aitp/profiling/aitp-arena-checkers/$c.yaml" > "$arena/checkers/$c.yaml"
        rm -rf "$arena/_build/checkers/$c"
        # rustup's cargo first, for the musl target (see setup)
        in_arena bash -c "PATH=\$HOME/.cargo/bin:\$PATH RUSTUP_TOOLCHAIN=$AITP_TOOLCHAIN ./lka.py build-checker $c"
    done
    local llvm
    llvm=$(RUSTUP_TOOLCHAIN=$AITP_TOOLCHAIN "$HOME/.cargo/bin/rustc" -vV | sed -n 's/^LLVM version: //p')
    if [[ $llvm == "$(cat "$aitp/pgo/llvm-version")" ]]; then
        echo "== PGO: on (LLVM $llvm)"
    else
        echo "== PGO: OFF (rustc LLVM $llvm, profile $(cat "$aitp/pgo/llvm-version"))"
    fi
    rm -rf "$arena/_results"
    perf_check
    echo "== load: $(cat /proc/loadavg)"
    in_arena python3 "$aitp/scripts/arena-interleaved.py" "$@"
    tar -C "$arena" -czf "$HOME/results.tgz" _results
    echo "== run done: $HOME/results.tgz"
}

runner() {
    local dir=$HOME/actions-runner version
    version=$(curl -fsSL https://api.github.com/repos/actions/runner/releases/latest | sed -n 's/.*"tag_name": "v\([^"]*\)".*/\1/p')
    rm -rf "$dir"
    mkdir -p "$dir"
    curl -fsSL "https://github.com/actions/runner/releases/download/v$version/actions-runner-linux-x64-$version.tar.gz" | tar -xz -C "$dir"
    sudo "$dir/bin/installdependencies.sh" >/dev/null
    # At boot, a VM whose metadata has a `jitconfig` (from the workflow) runs
    # that one job; other VMs (made by gcp-bench.sh) do nothing.
    sudo tee /usr/local/bin/aitp-runner-start >/dev/null <<EOS
#!/bin/bash
jit=\$(curl -fsS -H Metadata-Flavor:Google http://metadata.google.internal/computeMetadata/v1/instance/attributes/jitconfig) || exit 0
cd $dir && exec ./run.sh --jitconfig "\$jit"
EOS
    sudo chmod 755 /usr/local/bin/aitp-runner-start
    sudo tee /etc/systemd/system/aitp-runner.service >/dev/null <<EOS
[Unit]
Description=One-job GitHub Actions runner for the AITP benchmark
Wants=network-online.target
After=network-online.target nix-daemon.service

[Service]
Type=simple
User=$USER
ExecStart=/usr/local/bin/aitp-runner-start

[Install]
WantedBy=multi-user.target
EOS
    sudo systemctl daemon-reload
    sudo systemctl enable aitp-runner.service
    echo "== runner $version installed"
}

cmd=${1:?usage: gcp-remote.sh setup ARENA_REV | run AITP_REV [ARGS]}
shift
case $cmd in
setup) setup "$@" ;;
tests) build_tests "$@" ;;
runner) runner ;;
slean) load_nix; slean_fallback ;;
run) run "$@" ;;
perf) perf_check ;;
*) echo "unknown command: $cmd" >&2; exit 2 ;;
esac
