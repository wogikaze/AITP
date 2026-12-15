#!/bin/sh
# Expectation tests for scripts/rustc-pgo with a fake rustc.
# Usage: rustc-pgo-test.sh PATH/TO/scripts/rustc-pgo
# Builds a sandbox (repo root and sysroot paths with spaces, globs and commas)
# under a new mktemp directory, which it leaves in place and prints.
set -u
src=$1
T=$(mktemp -d "${TMPDIR:-/tmp}/rustc-pgo-test.XXXXXX")/'wrap test [a]*,b'
SYS="$T/sys root,x*"; GCCLD="$SYS/lib/rustlib/x86_64-unknown-linux-gnu/bin/gcc-ld"
mkdir -p "$T/repo/scripts" "$T/repo/pgo" "$GCCLD" "$T/nolld/lib/rustlib/x86_64-unknown-linux-gnu/bin"
cp "$src" "$T/repo/scripts/rustc-pgo"; chmod +x "$T/repo/scripts/rustc-pgo"
LV=17.0.0; echo "$LV" > "$T/repo/pgo/llvm-version"; : > "$T/repo/pgo/aitp.profdata"
printf '#!/bin/sh\n' > "$GCCLD/ld.lld"; chmod +x "$GCCLD/ld.lld"
cat > "$T/fake-rustc" <<EOS
#!/bin/sh
case "\$1" in
-vV) echo "host: x86_64-unknown-linux-gnu"; echo "LLVM version: \${FAKE_LLVM:-$LV}"; exit 0 ;;
--print) echo "\${FAKE_SYSROOT}"; exit 0 ;;
esac
for a in "\$@"; do printf 'ARG<%s>\n' "\$a"; done
EOS
chmod +x "$T/fake-rustc"
W="$T/repo/scripts/rustc-pgo"; R="$T/fake-rustc"; PROF="$T/repo/pgo/aitp.profdata"
fail=0
check() {
    name=$1; want=$2; shift 2
    got=$(FAKE_SYSROOT=${FAKE_SYSROOT-$SYS} "$W" "$R" "$@" | grep -E 'profile-use|fuse-ld|-B|link-arg')
    if [ "$got" = "$want" ]; then echo "PASS $name"; else echo "FAIL $name"; printf '  want:\n%s\n  got:\n%s\n' "$want" "$got"; fail=1; fi
}
BIN="--crate-name aitp --edition=2024 src/main.rs --crate-type bin -C opt-level=3 --target x86_64-unknown-linux-musl"
LLD="ARG<-Cprofile-use=$PROF>
ARG<-Clink-arg=-B$GCCLD>
ARG<-Clink-arg=-fuse-ld=lld>"
PONLY="ARG<-Cprofile-use=$PROF>"
check default-bin "$LLD" $BIN
check lib-crate "$PONLY" --crate-name aitp src/lib.rs --crate-type lib -C opt-level=3 --target x86_64-unknown-linux-musl
check gnu-target "$PONLY" --crate-name aitp --crate-type bin -C opt-level=3 --target x86_64-unknown-linux-gnu
check custom-linker-sep "$PONLY" $BIN -C linker=/opt/my-cc
check custom-linker-joined "$PONLY" $BIN -Clinker=/opt/my-cc
check linker-flavor "$PONLY" $BIN -C linker-flavor=gnu-lld-cc
check fuse-ld-given "ARG<-Clink-arg=-fuse-ld=bfd>
$PONLY" $BIN -Clink-arg=-fuse-ld=bfd
check layout-build-order "ARG<link-arg=-Wl,--symbol-ordering-file=/x/order.txt>
ARG<link-arg=-fuse-ld=lld>
$PONLY" $BIN -C link-arg=-Wl,--symbol-ordering-file=/x/order.txt -C link-arg=-fuse-ld=lld
FAKE_SYSROOT="$T/nolld" check no-bundled-lld "$PONLY" $BIN
FAKE_LLVM=0.0.0 check llvm-mismatch "" $BIN
check ext-profile-use "ARG<-Cprofile-use=/p/x.profdata>" $BIN -Cprofile-use=/p/x.profdata
AITP_LINK_LLD=1 check ext-profile-use-optin "ARG<-Cprofile-use=/p/x.profdata>
ARG<-Clink-arg=-B$GCCLD>
ARG<-Clink-arg=-fuse-ld=lld>" $BIN -Cprofile-use=/p/x.profdata
AITP_LINK_LLD=1 check ext-profile-use-optin-custom-linker "ARG<-Cprofile-use=/p/x.profdata>" $BIN -Cprofile-use=/p/x.profdata -C linker=/opt/cc
check profile-generate "" $BIN -Cprofile-generate=/g
check test-build-opt0 "" --crate-name aitp --crate-type bin -C opt-level=0 --target x86_64-unknown-linux-musl
mv "$PROF" "$PROF.off"; check no-profile "" $BIN; mv "$PROF.off" "$PROF"
echo "sandbox: $T"
exit $fail
