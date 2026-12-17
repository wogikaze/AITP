#!/usr/bin/env python3
"""Collect attribution in two passes or compare stripped Arena builds."""
import argparse
import csv
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import shutil
import statistics
import subprocess
import sys
from types import SimpleNamespace

HERE = Path(__file__).resolve().parent
EVENTS = ("instructions:u", "cycles:u", "cache-misses", "branch-misses", "dTLB-load-misses")


def load_script(name):
    spec = importlib.util.spec_from_file_location(name, HERE / (name + ".py"))
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def digest(path):
    with path.open("rb") as src:
        return hashlib.file_digest(src, "sha256").hexdigest()


def build(binary, mode):
    info = Path(str(binary) + ".json")
    if not info.exists():
        sys.exit(f"missing {info}, rebuild with scripts/arena-build.sh")
    data = json.loads(info.read_text())
    if data["mode"] != mode or data["sha256"] != digest(binary):
        sys.exit(f"{binary}: wrong build mode or digest")
    return data


def environment(args):
    # No inherited diagnostics, tracing, load-only or stale run settings.
    env = {k: v for k, v in os.environ.items() if not k.startswith("AITP_")}
    env.update(LC_ALL="C", AITP_THREADS=str(args.threads))
    return env


def save(path, obj):
    path.write_text(json.dumps(obj, indent=2, ensure_ascii=False) + "\n")


def counters(path):
    values = dict.fromkeys(EVENTS)
    with path.open() as src:
        for row in csv.reader(src, delimiter=";"):
            if len(row) >= 3 and row[2] in values and row[0].strip().isdigit():
                values[row[2]] = int(row[0])
    return values


def have_perf(env):
    if not shutil.which("perf"):
        return False
    p = subprocess.run(["perf", "stat", "-x", ";", "-e", "instructions:u", "--", "true"],
                       capture_output=True, env=env, text=True)
    return p.returncode == 0 and any(line.split(";")[0].strip().isdigit()
                                     for line in p.stderr.splitlines() if "instructions:u" in line)


def stat(cmd, env, file, timeout, expected):
    # Separate invocation so perf startup and its RSS never enter the wall/RSS run.
    run = ["perf", "stat", "-x", ";", "-o", file, "-e", ",".join(EVENTS), "--", *cmd]
    p = subprocess.run(run, env=env, stdout=subprocess.DEVNULL, timeout=timeout)
    data = counters(file)
    if data["instructions:u"] is None:
        # Hosts with paranoid=2 can allow instructions:u but deny events
        # that include the kernel. Never manufacture counts for them.
        run[run.index(",".join(EVENTS))] = "instructions:u,cycles:u"
        p = subprocess.run(run, env=env, stdout=subprocess.DEVNULL, timeout=timeout)
        data = counters(file)
    if p.returncode != expected or data["instructions:u"] is None:
        sys.exit(f"perf stat failed or checker verdict changed: {file}")
    return data


def collect(args):
    out = args.output
    binary = args.binary.resolve()
    env = environment(args)
    meta = dict(build=build(binary, "attribution"), input_sha256=digest(args.input),
                threads=args.threads, stats=args.stats, trace=args.trace, complete=False)
    out.mkdir(parents=True, exist_ok=False)
    save(out / "run.json", meta)
    cmd = [binary, args.input.resolve()]
    settings = dict(env, AITP_ATTR_DIR=str(out.resolve()))
    if args.trace:
        settings["AITP_HC_TRACE_DECL"] = args.trace
    if args.stats:
        settings["AITP_HC_STATS"] = "1"
    expected = 0 if args.expect == "accept" else 1
    code = subprocess.run(cmd, env=settings, timeout=args.timeout).returncode
    if code != expected:
        sys.exit(f"unexpected verdict in declaration pass: exit {code}")
    for name in ("decls.ndjson", "memory.ndjson", "trace.ndjson"):
        if not (out / name).exists():
            sys.exit(f"attribution output missing: {name}")
    # Keep output from the other pass out of the sampled call stacks.
    perf = args.sampler != "sigprof" and have_perf(env)
    raw = out / "samples.raw"
    if perf:
        meta["perf_stat"] = stat(cmd, env, out / "stat.csv", args.timeout, expected)
        data = out / "perf.data"
        record = ["perf", "record", "-e", "instructions:u", "-c", str(args.period),
                  "--call-graph", "fp", "-o", data, "--", *cmd]
        with (out / "record.log").open("w") as log:
            code = subprocess.run(record, env=env, stderr=log, timeout=args.timeout).returncode
        if code != expected or not data.exists() or not data.stat().st_size:
            sys.exit(f"perf record failed or verdict changed, see {out / 'record.log'}")
        with raw.open("wb") as dst:
            subprocess.run(["perf", "script", "-i", data, "--no-inline", "-F", "tid,event,ip"],
                           stdout=dst, check=True, env=env)
        meta.update(sampler="instructions:u", period=args.period)
    else:
        if args.sampler == "perf":
            sys.exit("instructions:u unavailable")
        code = subprocess.run(cmd, env=dict(env, AITP_PROFILE=str(raw)), timeout=args.timeout).returncode
        if code != expected:
            sys.exit(f"unexpected verdict under SIGPROF: exit {code}")
        meta.update(sampler="SIGPROF", period_us=1000)
    n = load_script("profile-report").report(binary, raw, perf, out / "samples.folded", 30)
    if perf:
        meta["sampled_to_stat"] = n * args.period / max(meta["perf_stat"]["instructions:u"], 1)
    if not n:
        print("No samples. Use a longer input or a smaller --period.", file=sys.stderr)
    if digest(args.input) != meta["input_sha256"]:
        sys.exit("input changed while profiling")
    meta.update(samples=n, exit_code=expected, complete=True)
    save(out / "run.json", meta)


def aggregate(rows, operation):
    result = {}
    for key in rows[0]:
        values = [row[key] for row in rows]
        result[key] = operation(values) if None not in values else None
    return result


def summarize(runs):
    by_case, groups = {}, {}
    for case, values in runs.items():
        by_case[case] = {side: aggregate(rows, statistics.median) for side, rows in values.items()}
        group = case if case.startswith("large/") else case.rpartition("/")[0]
        groups.setdefault(group, []).append(case)
    totals = {}
    for group, cases in groups.items():
        totals[group] = {}
        for side in ("base", "head"):
            rows = [by_case[case][side] for case in cases]
            total = aggregate(rows, sum)
            total["rss_bytes"] = aggregate(rows, max)["rss_bytes"]
            totals[group][side] = total
    for entry in [*by_case.values(), *totals.values()]:
        entry["head_over_base"] = {
            k: entry["head"][k] / b if b and entry["head"][k] is not None else None
            for k, b in entry["base"].items()
        }
    return dict(cases=by_case, groups=totals)


def compare(args):
    arena = load_script("run-arena")
    out = args.output
    env = environment(args)
    builds = {key: build(getattr(args, key), "arena") for key in ("base", "head")}
    for k in ("rustc", "rustflags", "link", "pgo", "training_sha256", "pgo_repeat"):
        if builds["base"][k] != builds["head"][k]:
            sys.exit(f"build metadata differs: {k}")
    pmu = have_perf(env)
    if not pmu:
        print("PMU unavailable, perf metrics will be null", file=sys.stderr)
    out.mkdir(parents=True, exist_ok=False)
    meta = dict(builds=builds, threads=args.threads, reps=args.reps,
                perf_stat=pmu, input_sha256={}, complete=False)
    runs = {}
    save(out / "run.json", meta)
    for i in range(args.reps):
        for side in (("head", "base") if i % 2 else ("base", "head")):
            folder = out / f"{i}-{side}"
            config = SimpleNamespace(suite=args.suite, checker=getattr(args, side),
                                     output=folder / "results.tsv", logs=folder / "logs",
                                     only=args.only, skip=args.skip, diag=None, memory_limit=None,
                                     arena_repo=None if args.no_large else args.arena_repo,
                                     timeout=args.timeout)
            measurements = []

            def measure(cmd, timeout, log, _env, limit):
                path = cmd[1]
                key = str(path)
                if key not in meta["input_sha256"]:
                    meta["input_sha256"][key] = digest(path)
                code, wall, rss = arena.measure(cmd, timeout, log, env, limit)
                counts = dict.fromkeys(EVENTS)
                if pmu and code in (0, 1):
                    counts = stat(cmd, env, log.with_suffix(".stat"), timeout, code)
                measurements.append(dict(wall_s=wall, rss_bytes=rss, **counts))
                return code, wall, rss

            results = arena.run_suite(config, measure_case=measure)
            failures = [dict(case=r.case, expected=r.expected, outcome=r.outcome)
                        for r in results if r.verdict != "correct"]
            if failures or not results:
                save(out / "run.json", dict(meta, failures=failures, failed_run=folder.name))
                sys.exit(f"correctness gate failed or empty suite: {config.output}")
            if runs and set(runs) != {r.case for r in results}:
                sys.exit("test set changed")
            for result, row in zip(results, measurements, strict=True):
                runs.setdefault(result.case, {"base": [], "head": []})[side].append(row)
    if any(digest(Path(k)) != v for k, v in meta["input_sha256"].items()):
        sys.exit("input changed while comparing")
    summary = summarize(runs)
    save(out / "summary.json", summary)
    save(out / "run.json", dict(meta, complete=True))
    print(json.dumps(summary["groups"], indent=2))


def positive(value):
    n = int(value)
    if n <= 0:
        raise argparse.ArgumentTypeError("positive integer required")
    return n


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    subs = ap.add_subparsers(required=True)
    collect_cmd = subs.add_parser("collect")
    collect_cmd.add_argument("input", type=Path)
    collect_cmd.add_argument("--binary", type=Path, default=Path("target/profile-build/aitp"))
    collect_cmd.add_argument("--expect", choices=["accept", "reject"], default="accept")
    collect_cmd.add_argument("--sampler", choices=["auto", "perf", "sigprof"], default="auto")
    collect_cmd.add_argument("--period", type=positive, default=1_000_000)
    collect_cmd.add_argument("--stats", action="store_true")
    collect_cmd.add_argument("--trace", default=os.getenv("AITP_HC_TRACE_DECL"))
    collect_cmd.set_defaults(run=collect)
    compare_cmd = subs.add_parser("compare")
    compare_cmd.add_argument("suite", type=Path)
    compare_cmd.add_argument("base", type=Path)
    compare_cmd.add_argument("head", type=Path)
    compare_cmd.add_argument("--reps", type=positive, default=5)
    compare_cmd.add_argument("--arena-repo", type=Path, default=HERE.parents[1] / "lean-kernel-arena")
    compare_cmd.add_argument("--no-large", action="store_true")
    for name in ("only", "skip"):
        compare_cmd.add_argument("--" + name, action="append", default=[])
    compare_cmd.set_defaults(run=compare)
    for sub in (collect_cmd, compare_cmd):
        sub.add_argument("--threads", type=positive, required=True)
        sub.add_argument("--timeout", type=positive, default=3600)
        sub.add_argument("-o", "--output", type=Path, required=True)
    args = ap.parse_args()
    args.run(args)


if __name__ == "__main__":
    main()
