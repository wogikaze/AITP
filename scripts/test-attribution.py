"""Regression tests using a real ELF fixture and tiny substitute checkers."""
import io
import json
import os
from pathlib import Path
import runpy
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest

HERE = Path(__file__).resolve().parent
PROFILE = HERE / "aitp-profile.py"
prof = runpy.run_path(str(PROFILE))
report = prof["load_script"]("profile-report")


class Attribution(unittest.TestCase):
    def setUp(self):
        temp = TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)

    def test_elf(self):
        src = self.root / "fixture.c"
        src.write_text("static inline __attribute__((always_inline)) int plus(int n){return n+9;}\n"
                       "int work(int n){return plus(n);}\nint main(){return 0;}\n")
        exe = self.root / "fixture"
        # No `endbr64` at the entry: the sampled address is then inlined `plus`.
        subprocess.run(["cc", "-O2", "-g", "-no-pie", "-fcf-protection=none", src, "-o", exe], check=True)
        symbols = subprocess.check_output(["nm", exe], text=True)
        addr = int(next(l for l in symbols.splitlines() if l.endswith(" T work")).split()[0], 16)
        raw, folded = self.root / "raw", self.root / "folded"
        raw.write_bytes(b"map 400000-500000 r-xp 00000000 00:00 1\nsigprof-v2\n" +
                        struct.pack("<65Q", 37, addr, 0x7fff00000001, *([0] * 62)) * 2)
        self.assertEqual(report.report(exe, raw, False, folded, 0), 2)
        row = folded.read_text()
        self.assertTrue(row.startswith("tid=37;?;work ("), row)
        self.assertIn("plus (", row)
        self.assertIn("fixture.c:1", row)
        self.assertTrue(row.endswith(" 2\n"))
        self.assertNotIn("_fini", row)

    def test_legacy_and_truncated(self):
        s = b"map 2000-3000 r-xp 00001000 00:00 1\n2010 2021 fffff\n"
        self.assertEqual(list(report.sigprof(io.BytesIO(s), True)), [(0, (0x1010, 0x1020, 0))])
        with self.assertRaises(ValueError):
            list(report.sigprof(io.BytesIO(b"sigprof-v2\nshort"), False))

    def test_perf(self):
        src = b" 345 instructions:u:\n  402001\n  402030\n\n123/456 instructions:u:  402009\n"
        self.assertEqual(list(report.perf_script(io.BytesIO(src))),
                         [(345, (0x402001, 0x402030)), (456, (0x402009,))])
        csv = self.root / "stat"
        csv.write_text("123;;instructions:u;1;100\n<not supported>;;cycles:u;1;0\n")
        self.assertEqual(prof["counters"](csv)["instructions:u"], 123)
        self.assertIsNone(prof["counters"](csv)["cycles:u"])

    def test_grouping(self):
        rows = {"base": [{"rss_bytes": x, "wall_s": x, "instructions:u": None} for x in (3, 1, 20)],
                "head": [{"rss_bytes": 2, "wall_s": 1, "instructions:u": None}]}
        data = prof["summarize"]({k: rows for k in ("good/a/x", "good/a/y", "large/nse", "large/mathlib")})
        group = data["groups"]["good/a"]
        self.assertEqual(group["base"]["wall_s"], 6)
        self.assertEqual(group["base"]["rss_bytes"], 3)
        self.assertEqual(group["head_over_base"]["rss_bytes"], 2 / 3)
        self.assertIsNone(group["head_over_base"]["instructions:u"])
        self.assertEqual(len(data["groups"]), 3)

    def checker(self, name, code, mode="arena"):
        checker = self.root / name
        checker.write_text("#!/bin/sh\n" + code + "\n")
        checker.chmod(0o755)
        meta = dict(mode=mode, sha256=prof["digest"](checker), rustc="fixture", rustflags="",
                    link="static", pgo=True, training_sha256="test", pgo_repeat=3)
        Path(str(checker) + ".json").write_text(json.dumps(meta))
        return checker

    def compare(self, broken=False):
        for kind in ("good", "bad"):
            folder = self.root / kind
            folder.mkdir()
            (folder / "case.ndjson").write_text("{}")
        check = 'test "$AITP_THREADS" = 3 || exit 2\ncase "$1" in */bad/*) exit 1;; esac'
        base = self.checker("base", check)
        head = self.checker("head", "exit 0" if broken else check)
        return subprocess.run([sys.executable, PROFILE, "compare", self.root, base, head, "--threads", "3",
                               "--reps", "2", "--no-large", "-o", self.root / "ab"],
                              env=dict(os.environ, PATH=""), capture_output=True, text=True)

    def test_gate(self):
        p = self.compare(True)
        self.assertNotEqual(p.returncode, 0)
        self.assertIn("correctness gate failed", p.stderr)
        self.assertFalse((self.root / "ab/summary.json").exists())
        meta = json.loads((self.root / "ab/run.json").read_text())
        self.assertEqual(meta["failures"][0]["outcome"], "accept")

    def test_comparison(self):
        p = self.compare()
        self.assertEqual(p.returncode, 0, p.stderr)
        ab = self.root / "ab"
        self.assertEqual(len(list(ab.glob("*/results.tsv"))), 4)
        self.assertTrue(json.loads((ab / "run.json").read_text())["complete"])

    def test_collect(self):
        # Exercise both subprocess passes and binary v2 decoding without a PMU.
        binary = self.root / "fixture"
        src = self.root / "helper.c"
        src.write_text(r"""
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
int main(void) {
    const char *dir = getenv("AITP_ATTR_DIR");
    const char *raw = getenv("AITP_PROFILE");
    if (!!dir == !!raw) return 3;
    if (dir) {
        char path[2048];
        const char *files[] = {"decls", "memory", "trace"};
        for (int i = 0; i < 3; i++) {
            snprintf(path, sizeof(path), "%s/%s.ndjson", dir, files[i]);
            FILE *f = fopen(path, "w");
            if (!f) return 3;
            fclose(f);
        }
    } else {
        FILE *f = fopen(raw, "wb");
        fprintf(f, "sigprof-v2\n");
        uint64_t sample[65] = {77, (uintptr_t)main};
        fwrite(sample, sizeof(sample), 1, f);
        fclose(f);
    }
    return 0;
}
""")
        subprocess.run(["cc", "-g", "-no-pie", src, "-o", binary], check=True)
        prof["save"](Path(str(binary) + ".json"),
                     dict(mode="attribution", sha256=prof["digest"](binary)))
        out = self.root / "data"
        proc = subprocess.run([sys.executable, PROFILE, "collect", src, "--binary", binary,
                               "--threads", "3", "--sampler", "sigprof", "--stats", "--trace", "10", "-o", out],
                              env=dict(os.environ, AITP_PROFILE="stale", AITP_ATTR_DIR="stale"),
                              capture_output=True, text=True)
        self.assertEqual(proc.returncode, 0, proc.stderr)
        meta = json.loads((out / "run.json").read_text())
        self.assertEqual(meta["sampler"], "SIGPROF")
        self.assertEqual(meta["samples"], 1)
        self.assertIn("tid=77;main", (out / "samples.folded").read_text())

    def test_classification(self):
        detail = prof["load_script"]("profile-detail")
        block = [(1, "mov", "rax,QWORD PTR [rdi]"), (2, "mov", "QWORD PTR [rsi],rax"),
                 (3, "cmp", "rcx,rdx"), (4, "jae", "10 <slow>"),
                 (5, "call", "200 <memcpy>"), (6, "ret", ""),
                 (16, "lea", "rdi,[rip]"), (17, "call", "400 <panic_bounds_check>")]
        result = {}
        detail.classify(block, {1, 2, 3, 4, 5}, result)
        self.assertEqual([result[i][0] for i in range(1, 6)],
                         ["copy_candidate", "copy_candidate", "bounds_guard", "bounds_guard", "copy"])

    def test_callgrind(self):
        dump = self.root / "cg"
        dump.write_text("positions: instr line\nevents: Ir Dr Dw\n0x400 12 9 1 0\n"
                        "calls=1 0x500 12\n* * 500 90 30\n+4 +1 3 2\n")
        data = prof["load_script"]("profile-detail").callgrind_data(dump)
        self.assertEqual(data[0x400]["Ir"], 9)
        self.assertEqual(data[0x404]["Dr"], 2)

    def test_table_attribution(self):
        detail = prof["load_script"]("profile-detail")
        memory = self.root / "memory.ndjson"
        vec = {"val": dict(address=100, allocation_bytes=200)}
        with memory.open("w") as out:
            detail.write(out, dict(event="tables", tid=1, start_mono_ns=15, end_mono_ns=30,
                                   line=21, tables=vec, before_tables=vec))
        samples = {1: [[ts, 1234, addr, None, None, "unknown"] for ts, addr in
                       [(14, 105), (15, 100), (16, 300), (30, 110)]],
                   2: [[20, 1234, 100, None, None, "unknown"]]}
        detail.attribute(memory, samples)
        self.assertEqual(samples[1][1][3:], [21, "val", "both_boundaries"])
        self.assertEqual([r[4] for r in samples[1]], [None, "val", None, None])
        self.assertIsNone(samples[2][0][4])

    def test_build_guard(self):
        path = self.checker("checker", "exit 0")
        with self.assertRaises(SystemExit):
            prof["build"](path, "attribution")
        path.write_text("changed")
        with self.assertRaises(SystemExit):
            prof["build"](path, "arena")


if __name__ == "__main__":
    unittest.main()
