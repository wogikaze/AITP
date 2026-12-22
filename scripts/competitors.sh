#!/usr/bin/env bash
# Keep the competitors' built binaries, so that no benchmark builds them again.
#   scripts/competitors.sh save      register the ones built in the VM's arena
#                                    checkout as ~/competitors/NAME on the VM, and
#                                    keep a copy here ($STORE)
#   scripts/competitors.sh restore   put that copy on another VM (nix fetches the
#                                    libraries they link; nothing is compiled)
# scripts/quick-bench.sh runs them as @NAME. Rerun `save` only to move to a new
# version of a competitor.
# Env: GCP_ZONE (asia-northeast2-a), GCP_VM (aitp-all),
# STORE (~/.cache/aitp-bench/competitors.tgz).
set -euo pipefail
zone=${GCP_ZONE:-asia-northeast2-a}; vm=${GCP_VM:-aitp-all}
store=${STORE:-$HOME/.cache/aitp-bench/competitors.tgz}
on_vm() { gcloud compute ssh "$vm" --zone "$zone" --quiet --command "$1"; }

case ${1:-} in
save)
    on_vm "$(cat <<'EOS'
set -euo pipefail
. /nix/var/nix/profiles/default/etc/profile.d/nix-daemon.sh
arena=$HOME/lean-kernel-arena; built=$arena/_build/checkers; new=$HOME/competitors.new
rm -rf "$new"; mkdir "$new"
put() { # NAME FILE ARGS-BEFORE-INPUT ARGS-AFTER-INPUT
    mkdir "$new/$1"; cp "$built/$1/src/$2" "$new/$1/"
    printf '#!/bin/sh\nexec "$HOME/competitors/%s/%s" %s "$1" %s\n' "$1" "$2" "$3" "$4" > "$new/$1/run"
    ldd "$new/$1/$2" | grep -o '/nix/store/[^/]*' >> "$new/libs"
}
put slean slean-kcheck check '-j 8'
put rpylean rpylean-c check ''
put hyperlean hyperlean '-j 1' ''
julia=$(cd "$arena" && nix develop -c bash -c 'readlink -f "$(command -v julia)"' 2>/dev/null)
echo "${julia%/bin/julia}" >> "$new/libs"
mkdir "$new/lean-jl"; cp -r "$built/lean-jl/src" "$new/lean-jl/src"
cat > "$new/lean-jl/run" <<EOF
#!/bin/sh
cd "\$HOME/competitors/lean-jl/src" || exit 99
JULIA_DEPOT_PATH="\$HOME/competitors/lean-jl/depot" exec $julia -O3 --min-optlevel=3 --inline=yes --startup-file=no --threads=1 --project=. bin/check.jl "\$1"
EOF
sort -u -o "$new/libs" "$new/libs"
# Julia is in no binary cache, so its store paths travel with the copy
nix-store --export $(nix-store -qR "${julia%/bin/julia}") | gzip -1 > "$new/julia.nar.gz"
chmod +x "$new"/*/run
for c in slean rpylean hyperlean lean-jl; do
    echo "$c $(git -C "$built/$c/src" rev-parse HEAD)"
done > "$new/versions"
[[ ! -e $HOME/competitors ]] || mv "$HOME/competitors" "$HOME/competitors.old-$(date +%s)"
mv "$new" "$HOME/competitors"
# Fills lean-jl's precompile cache at its final path
"$HOME/competitors/lean-jl/run" "$arena/_build/tests/init-prelude.ndjson" >/dev/null
cat "$HOME/competitors/versions"
tar -C "$HOME" -czf "$HOME/competitors.tgz" competitors
EOS
)"
    mkdir -p "$(dirname "$store")"
    gcloud compute scp --zone "$zone" --quiet "$vm:competitors.tgz" "$store.new"
    \mv -f "$store.new" "$store"
    ls -l "$store"
    ;;
restore)
    gcloud compute scp --zone "$zone" --quiet "$store" "$vm:competitors.tgz"
    on_vm "$(cat <<'EOS'
set -euo pipefail
. /nix/var/nix/profiles/default/etc/profile.d/nix-daemon.sh
[[ ! -e $HOME/competitors ]] || mv "$HOME/competitors" "$HOME/competitors.old-$(date +%s)"
tar -C "$HOME" -xzf "$HOME/competitors.tgz"
gzip -dc "$HOME/competitors/julia.nar.gz" | sudo "$(command -v nix-store)" --import >/dev/null
xargs nix-store --add-root "$HOME/competitors/lib-root" --indirect -r < "$HOME/competitors/libs" >/dev/null
cat "$HOME/competitors/versions"
EOS
)"
    ;;
*) sed -n '2,/^set -euo/p' "$0" | sed '$d; s/^# \{0,1\}//'; exit 2 ;;
esac
