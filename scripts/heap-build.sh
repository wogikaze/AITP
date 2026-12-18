#!/usr/bin/env bash
# Separate musl/mimalloc diagnostics, never used by compare.
set -euo pipefail
cd "$(dirname "$0")/.."
target=x86_64-unknown-linux-musl
dest=target/heap-build
export CFLAGS="${CFLAGS:-} -DMI_PRIM_HAS_PROCESS_ATTACH -DMI_STAT=2"
export RUSTFLAGS="${RUSTFLAGS:--Ctarget-cpu=native} -Crelocation-model=static -Cforce-frame-pointers=yes"
export CARGO_PROFILE_RELEASE_DEBUG=1 CARGO_PROFILE_RELEASE_STRIP=false
cargo build --release --locked --target "$target" --target-dir "$dest" --features attribution --bin aitp
cp -f "$dest/$target/release/aitp" "$dest/aitp"
python3 - "$dest/aitp" <<'PY'
import hashlib, json, os, subprocess, sys
path = sys.argv[1]
with open(path, "rb") as binary:
    digest = hashlib.file_digest(binary, "sha256").hexdigest()
with open(path + ".json", "w") as dst:
    json.dump(dict(mode="heap", rustc=subprocess.check_output(["rustc", "-vV"], text=True),
                   rustflags=os.environ["RUSTFLAGS"], cflags=os.environ["CFLAGS"],
                   link="musl mimalloc", pgo=False, sha256=digest), dst, indent=2)
PY
