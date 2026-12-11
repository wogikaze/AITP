#!/usr/bin/env python3
"""Differential, GC-stress, configuration-axis, and NDJSON mutation test harness for AITP.

Modes compared:
  - reference : optional external reference kernel (--reference PATH)
  - baseline  : AITP_NBE=0 AITP_FAST_EVAL=0 (substitution kernel only)
  - nbe       : AITP_NBE=1 AITP_FAST_EVAL=0 (NbE without fast_eval)
  - optimized : AITP_NBE=1 AITP_FAST_EVAL=1 (all optimizations enabled)

Additional verification axes:
  - parallelism   : AITP_THREADS=1 vs 4 vs 12 (with AITP_FORCE_WORKERS=1)
  - session cache : AITP_SESSION_NODES=0 vs default
  - reader        : AITP_FAST_SCAN=0 (serde_json) vs default (fast scanner)
  - GC stress     : AITP_GC_LIMIT=512 (high-frequency) and AITP_GC_LIMIT=1 (every-step)
  - mutations     : deterministic NDJSON mutations verified across baseline/nbe/optimized
"""

import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
import json
import os
from pathlib import Path
import random
import shlex
import subprocess
import sys
import tempfile
import time


def run_case(cmd, path, env_overrides, timeout):
    env = os.environ.copy()
    # Clear any inherited AITP_* knobs for deterministic runs.
    for k in list(env):
        if k.startswith("AITP_"):
            del env[k]
    env.update(env_overrides)
    argv = list(cmd) + [str(path)] if isinstance(cmd, (list, tuple)) else [str(cmd), str(path)]
    start = time.monotonic()
    try:
        proc = subprocess.run(
            argv,
            env=env,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            timeout=timeout,
            text=True,
        )
        elapsed = time.monotonic() - start
        if proc.returncode == 0:
            verdict = "accept"
        elif proc.returncode == 1:
            verdict = "reject"
        elif proc.returncode == 2:
            verdict = "decline"
        else:
            verdict = f"crash({proc.returncode})"
        tail_lines = proc.stderr.strip().splitlines()[-1:] or proc.stdout.strip().splitlines()[-1:] or [""]
        return verdict, elapsed, tail_lines
    except subprocess.TimeoutExpired:
        return "timeout", timeout, ["timeout"]


def collect_cases(arena_dir):
    cases = []
    for kind in ("good", "bad"):
        root = arena_dir / kind
        if not root.exists():
            continue
        for p in sorted(root.rglob("*.ndjson")):
            rel = p.relative_to(arena_dir).as_posix()
            expected = "accept" if kind == "good" else "reject"
            cases.append((rel, p, expected))
    return cases


def check_agreement(label, results, expected=None):
    """Ensure no two decisive modes disagree and no crashes occur."""
    errors = []
    decisive = {}
    for mode, (verdict, _elapsed, tail) in results.items():
        if verdict.startswith("crash"):
            errors.append(f"{label} [{mode}]: {verdict} ({tail[0]})")
        elif verdict in ("accept", "reject"):
            decisive[mode] = verdict
            if expected is not None and verdict != expected:
                errors.append(
                    f"{label} [{mode}]: expected {expected}, got {verdict} ({tail[0]})"
                )
    if len(set(decisive.values())) > 1:
        summary = ", ".join(f"{m}={v}" for m, v in decisive.items())
        errors.append(f"{label}: MODE DISAGREEMENT ({summary})")
    return errors


def mutate_ndjson(src_path, rng):
    """Generate deterministic sound-breaking mutations of a valid export NDJSON."""
    lines = src_path.read_text(encoding="utf-8").splitlines()
    parsed = [json.loads(line) for line in lines]
    name_by_id = {}
    for obj in parsed:
        if "in" in obj:
            nid = obj["in"]
            if "str" in obj:
                pre = name_by_id.get(obj["str"]["pre"], "")
                name_by_id[nid] = (pre + "." if pre else "") + obj["str"]["str"]
            elif "num" in obj:
                pre = name_by_id.get(obj["num"]["pre"], "")
                name_by_id[nid] = (pre + "." if pre else "") + str(obj["num"]["i"])

    mutations = []

    def emit(tag, mutated_objs):
        content = "\n".join(json.dumps(o, separators=(",", ":")) for o in mutated_objs) + "\n"
        mutations.append((tag, content))

    # 1. Perturb a natVal literal (`n -> n + 1`) near the end of the file.
    nat_indices = [i for i, o in enumerate(parsed) if "ie" in o and "natVal" in o]
    if nat_indices:
        idx = nat_indices[-1]
        objs = [dict(o) for o in parsed]
        val = int(objs[idx]["natVal"])
        objs[idx]["natVal"] = str(val + 1)
        emit("natVal+1", objs)

    # 2. Swap Bool.true <-> Bool.false in the last const expression referencing one.
    true_ids = {nid for nid, nm in name_by_id.items() if nm == "Bool.true"}
    false_ids = {nid for nid, nm in name_by_id.items() if nm == "Bool.false"}
    if true_ids and false_ids:
        tid = next(iter(true_ids))
        fid = next(iter(false_ids))
        bool_exprs = [
            i
            for i, o in enumerate(parsed)
            if "ie" in o and "const" in o and o["const"]["name"] in (tid, fid)
        ]
        if bool_exprs:
            idx = bool_exprs[-1]
            objs = [dict(o) for o in parsed]
            c = dict(objs[idx]["const"])
            c["name"] = fid if c["name"] == tid else tid
            objs[idx]["const"] = c
            emit("swapBool", objs)

    # 3. Corrupt the last projection field index (`idx -> idx + 1`).
    proj_indices = [i for i, o in enumerate(parsed) if "ie" in o and "proj" in o]
    if proj_indices:
        idx = proj_indices[-1]
        objs = [dict(o) for o in parsed]
        p = dict(objs[idx]["proj"])
        p["idx"] = p["idx"] + 1
        objs[idx]["proj"] = p
        emit("projIdx+1", objs)

    # 4. Corrupt the last theorem's value by replacing it with its own type (Prop vs proof).
    thm_indices = [i for i, o in enumerate(parsed) if "thm" in o]
    if thm_indices:
        idx = thm_indices[-1]
        objs = [dict(o) for o in parsed]
        t = dict(objs[idx]["thm"])
        t["value"] = t["type"]
        objs[idx]["thm"] = t
        emit("thmValEqType", objs)

    # 5. Corrupt a universe `succ` level (`il` succ -> 0) in the last `il` succ record.
    succ_indices = [i for i, o in enumerate(parsed) if "il" in o and "succ" in o]
    if succ_indices:
        idx = succ_indices[-1]
        objs = [dict(o) for o in parsed]
        objs[idx] = {"il": objs[idx]["il"], "succ": objs[idx]["succ"] + 1}
        # Only valid if `succ + 1` exists as an earlier level, otherwise swap to 0:
        if objs[idx]["succ"] >= objs[idx]["il"]:
            objs[idx] = {"il": objs[idx]["il"], "max": [0, 0]}
        emit("corruptLevel", objs)

    # 6. Perturb a random `bvar` in the last quarter of expressions.
    bvar_indices = [
        i for i, o in enumerate(parsed) if i >= len(parsed) * 3 // 4 and "ie" in o and "bvar" in o
    ]
    if bvar_indices:
        idx = rng.choice(bvar_indices)
        objs = [dict(o) for o in parsed]
        objs[idx]["bvar"] = objs[idx]["bvar"] + 1
        emit("bvar+1", objs)

    return mutations


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("arena", type=Path, help="Path to target/arena directory")
    ap.add_argument(
        "--binary",
        type=Path,
        default=Path("target/release/aitp"),
        help="Path to aitp release binary",
    )
    ap.add_argument(
        "--reference",
        type=str,
        default=None,
        help="Optional external reference Lean kernel command (e.g. 'leanchecker --from-export')",
    )
    ap.add_argument("--quick", action="store_true", help="Fast CI subset (~10-20s)")
    ap.add_argument("--timeout", type=float, default=15.0, help="Per-run timeout in seconds")
    ap.add_argument("--jobs", type=int, default=min(8, os.cpu_count() or 4))
    ap.add_argument("--seed", type=int, default=42)
    args = ap.parse_args()

    if not args.binary.exists():
        print(f"error: binary not found: {args.binary}", file=sys.stderr)
        return 2

    all_cases = collect_cases(args.arena)
    if not all_cases:
        print(f"error: no NDJSON cases found under {args.arena}", file=sys.stderr)
        return 2

    failures = []
    t_start = time.monotonic()

    # ------------------------------------------------------------------
    # Phase 1: 4-mode differential testing (Reference / Baseline / NbE / Optimized)
    # ------------------------------------------------------------------
    modes = {
        "baseline": ([str(args.binary)], {"AITP_NBE": "0", "AITP_FAST_EVAL": "0"}),
        "nbe": ([str(args.binary)], {"AITP_NBE": "1", "AITP_FAST_EVAL": "0"}),
        "optimized": ([str(args.binary)], {"AITP_NBE": "1", "AITP_FAST_EVAL": "1"}),
    }
    if args.reference is not None:
        modes["reference"] = (shlex.split(args.reference), {})

    # In --quick mode, run all bugs/corner-cases/other/tutorial + fast perf cases.
    heavy_perf = {
        "good/perf/gf3-matrix-product.ndjson",
        "good/perf/grind-field-kernel-cancel.ndjson",
        "good/perf/grind-ring-5.ndjson",
        "good/perf/magma-list-deep-n36.ndjson",
        "good/perf/magma-list-pair-n21.ndjson",
        "good/perf/fueled-chain.ndjson",
        "bad/perf/ite-taken-branch-bad.ndjson",
    }
    mode_cases = [
        c for c in all_cases if (not args.quick or c[0] not in heavy_perf)
    ]

    print(f"[1/4] Mode differential test ({len(modes)} modes x {len(mode_cases)} cases)...")
    mode_timeouts = {m: 0 for m in modes}

    def run_mode_case(item):
        rel, path, expected = item
        res = {}
        for m, (bin_path, env_ov) in modes.items():
            # Keep baseline timeout tighter on heavy cases to avoid stalls.
            tlim = args.timeout if m != "baseline" else min(args.timeout, 8.0)
            res[m] = run_case(bin_path, path, env_ov, tlim)
        return rel, expected, res

    with ThreadPoolExecutor(max_workers=args.jobs) as ex:
        futs = [ex.submit(run_mode_case, c) for c in mode_cases]
        for fut in as_completed(futs):
            rel, expected, res = fut.result()
            for m, (v, _, _) in res.items():
                if v == "timeout":
                    mode_timeouts[m] += 1
            failures.extend(check_agreement(f"modes:{rel}", res, expected))

    print(
        "      done; timeouts:",
        ", ".join(f"{m}={c}" for m, c in mode_timeouts.items()),
    )

    # ------------------------------------------------------------------
    # Phase 2: Configuration axes (parallelism / session cache / serde_json reader)
    # ------------------------------------------------------------------
    axis_names = [
        "good/init-prelude.ndjson",
        "good/other/sparse-name-index.ndjson",
        "good/perf/fueled-chain.ndjson",
        "good/perf/proj-lazy-struct.ndjson",
        "good/perf/ite-taken-branch.ndjson",
        "good/perf/short-circuit-and.ndjson",
        "good/perf/magma-list-deep-n21.ndjson",
        "good/perf/grind-field-kernel-cancel.ndjson",
        "bad/perf/ite-taken-branch-bad.ndjson",
        "bad/perf/short-circuit-and-bad.ndjson",
        "bad/perf/unfold-before-literal-bad.ndjson",
        "bad/tutorial/105_proofIrrelevanceBad.ndjson",
        "bad/tutorial/140_falseFromUnsafe.ndjson",
    ]
    case_map = {rel: (rel, p, exp) for rel, p, exp in all_cases}
    axis_cases = [case_map[n] for n in axis_names if n in case_map]

    axis_configs = {
        "threads=1": {"AITP_THREADS": "1"},
        "threads=4-forced": {"AITP_THREADS": "4", "AITP_FORCE_WORKERS": "1"},
        "threads=12-forced": {"AITP_THREADS": "12", "AITP_FORCE_WORKERS": "1"},
        "session=off": {"AITP_SESSION_NODES": "0"},
        "unindexed=on": {"AITP_UNINDEXED_ARENA": "1"},
        "reader=serde": {"AITP_FAST_SCAN": "0"},
        "reader=serde+t4": {
            "AITP_FAST_SCAN": "0",
            "AITP_THREADS": "4",
            "AITP_FORCE_WORKERS": "1",
        },
    }

    print(
        f"[2/4] Configuration axis differential test ({len(axis_configs)} configs x {len(axis_cases)} cases)..."
    )

    def run_axis_case(item):
        rel, path, expected = item
        res = {}
        for cfg, env_ov in axis_configs.items():
            res[cfg] = run_case(args.binary, path, env_ov, args.timeout)
        return rel, expected, res

    with ThreadPoolExecutor(max_workers=args.jobs) as ex:
        futs = [ex.submit(run_axis_case, c) for c in axis_cases]
        for fut in as_completed(futs):
            rel, expected, res = fut.result()
            failures.extend(check_agreement(f"axis:{rel}", res, expected))

    # ------------------------------------------------------------------
    # Phase 3: Copying GC stress tests (high-frequency + every-step GC)
    # ------------------------------------------------------------------
    gc_high_freq_cases = [
        "good/perf/magma-list-pair-n7.ndjson",
        "good/perf/magma-list-deep-n21.ndjson",
        "good/perf/magma-list-pair-n21.ndjson",
        "good/perf/grind-field-kernel-cancel.ndjson",
        "good/perf/gf3-matrix-product.ndjson",
    ]
    gc_every_step_cases = [
        "good/perf/magma-list-pair-n7.ndjson",
        "good/other/nat-lit-add.ndjson",
        "good/other/nat-lit-ble.ndjson",
    ]
    print("[3/4] Copying GC stress test (high-freq GC=512 & every-step GC=1)...")
    gc_jobs = []
    for name in gc_high_freq_cases:
        if name in case_map:
            gc_jobs.append(("gc=512", case_map[name], {"AITP_GC_LIMIT": "512"}))
    if "bad/perf/ite-taken-branch-bad.ndjson" in case_map:
        gc_jobs.append(
            (
                "gc=32768",
                case_map["bad/perf/ite-taken-branch-bad.ndjson"],
                {"AITP_GC_LIMIT": "32768"},
            )
        )
    for name in gc_every_step_cases:
        if name in case_map:
            gc_jobs.append(("gc=1", case_map[name], {"AITP_GC_LIMIT": "1"}))

    def run_gc_job(job):
        tag, (rel, path, expected), env_ov = job
        res = {
            "normal": run_case(args.binary, path, {}, args.timeout),
            tag: run_case(args.binary, path, env_ov, max(args.timeout, 30.0)),
        }
        return f"{tag}:{rel}", expected, res

    with ThreadPoolExecutor(max_workers=args.jobs) as ex:
        futs = [ex.submit(run_gc_job, j) for j in gc_jobs]
        for fut in as_completed(futs):
            label, expected, res = fut.result()
            failures.extend(check_agreement(f"gc:{label}", res, expected))
            for k, (v, dt, _) in res.items():
                if k != "normal":
                    print(f"      {label}: {v} ({dt:.2f}s)")

    # ------------------------------------------------------------------
    # Phase 4: Deterministic NDJSON Mutation Testing across baseline/nbe/optimized
    # ------------------------------------------------------------------
    mutation_seeds = [
        "good/tutorial/078_boolRecEqns.ndjson",
        "good/tutorial/081_listRecReduction.ndjson",
        "good/tutorial/083_And.right.ndjson",
        "good/other/nat-lit-add.ndjson",
        "good/other/nat-lit-ble.ndjson",
        "good/perf/proj-lazy-struct.ndjson",
        "good/perf/magma-list-pair-n7.ndjson",
        "good/perf/fueled-chain.ndjson",
    ]
    rng = random.Random(args.seed)
    mut_total = 0
    mut_rejected = 0
    mut_accepted = 0
    print(f"[4/4] NDJSON mutation differential test ({len(mutation_seeds)} seed files)...")
    with tempfile.TemporaryDirectory(prefix="aitp-mut-") as tmpdir:
        tmp = Path(tmpdir)
        mut_files = []
        for seed_name in mutation_seeds:
            if seed_name not in case_map:
                continue
            _, src_path, _ = case_map[seed_name]
            for tag, content in mutate_ndjson(src_path, rng):
                out = tmp / f"{src_path.stem}__{tag}.ndjson"
                out.write_text(content, encoding="utf-8")
                mut_files.append((f"{seed_name}::{tag}", out))

        def run_mut(item):
            label, mpath = item
            res = {}
            for m, (bin_path, env_ov) in modes.items():
                res[m] = run_case(bin_path, mpath, env_ov, args.timeout)
            return label, res

        with ThreadPoolExecutor(max_workers=args.jobs) as ex:
            futs = [ex.submit(run_mut, mf) for mf in mut_files]
            for fut in as_completed(futs):
                label, res = fut.result()
                mut_total += 1
                v_opt = res["optimized"][0]
                if v_opt == "reject":
                    mut_rejected += 1
                elif v_opt == "accept":
                    mut_accepted += 1
                # Note: some mutations (e.g. perturbing an unused bvar/literal) might
                # remain valid; what MUST hold is 100% agreement across ALL modes!
                failures.extend(check_agreement(f"mut:{label}", res, expected=None))

    print(
        f"      {mut_total} mutations tested across {len(modes)} modes "
        f"({mut_rejected} rejected, {mut_accepted} still-valid, 0 disagreements required)"
    )

    elapsed_all = time.monotonic() - t_start
    if failures:
        print(f"\nFAILED ({len(failures)} issue(s)) in {elapsed_all:.1f}s:", file=sys.stderr)
        for err in failures[:40]:
            print(f"  - {err}", file=sys.stderr)
        return 1
    print(f"\nALL DIFFERENTIAL, AXIS, GC-STRESS, AND MUTATION CHECKS PASSED in {elapsed_all:.1f}s!")
    return 0


if __name__ == "__main__":
    sys.exit(main())
