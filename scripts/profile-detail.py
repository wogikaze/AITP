"""Offline analysis of x86 instruction sites, allocations and worker skew."""
from bisect import bisect_left, bisect_right
from collections import Counter, defaultdict
import itertools
import json
import re
import shutil
import statistics
import struct
import subprocess


def write(out, row):
    print(json.dumps(row, ensure_ascii=False, separators=(",", ":")), file=out)


def summary(out):
    workers, counts, paths, hist, sizes = [], Counter(), Counter(), defaultdict(Counter), defaultdict(Counter)
    with (out / "decls.ndjson").open() as declarations:
        for line in declarations:
            d = json.loads(line)
            for row in ([d["first_attempt"], d] if "first_attempt" in d else [d]):
                paths[row["path"]] += 1
                hc = row.get("hc", {})
                counts.update(hc.get("counts", {}))
                for field, target in (("hist", hist), ("sizes", sizes)):
                    for key, values in hc.get(field, {}).items():
                        target[key].update(values)
    clears, latest, peak, rss = Counter(), {}, None, None
    with (out / "memory.ndjson").open("rb") as memory:
        for line in memory:
            if b'"event":"worker"' in line:
                worker = json.loads(line)
                workers.append(worker)
                latest.pop(worker["worker"], None)
            elif b'"event":"rss"' in line:
                row = json.loads(line)
                if rss is None or (row.get("Rss") or 0) > (rss.get("Rss") or 0):
                    rss = row
            elif b'"event":"clear"' in line:
                clears[json.loads(line)["reason"]] += 1
            elif b'"event":"tables"' in line:
                row = json.loads(line)
                clears.update(c["reason"] for c in row["clears"])
                latest[row["worker"]] = {k: row[k] for k in
                    ("ts_ns", "worker", "tid", "name", "line", "tables")}
                if row["new_hwm"] and (not peak or row["hwm_kib"] > peak["hwm_kib"]):
                    peak = dict(hwm_kib=row["hwm_kib"], observed_by=row["worker"],
                                latest_boundaries=list(latest.values()))
    (out / "peak.json").write_text(json.dumps(dict(high_water=peak, max_sampled_rss=rss),
                                               indent=2, ensure_ascii=False) + "\n")
    last = max((r["end_mono_ns"] for r in workers), default=0)
    median = statistics.median(r["end_mono_ns"] for r in workers) if workers else 0
    for r in workers:
        r["finish_slack_ns"] = last - r["end_mono_ns"]
        r["tail_over_median_ns"] = max(0, r["end_mono_ns"] - median)
        r["wait_fraction"] = r["queue_wait_ns"] / max(1, r["lifetime_ns"])
    return dict(attempt_paths=paths, clears=clears, workers=sorted(workers, key=lambda r: -r["end_mono_ns"]),
                counts=counts, hist=hist, sizes=sizes)


COPY = re.compile(r"memcpy|memmove|copy_nonoverlapping|copy_from_slice|core::ptr::copy\b")
BOUNDS = re.compile(r"panic_bounds_check|slice_(?:end|start|index|order).*fail|slice_error_fail")
INS = re.compile(r"^\s*([0-9a-f]+):\s+(\S+)\s*(.*)$")


def classify(block, wanted, result):
    # Stay within one disassembled function. Recognize branches to a cold
    # panic block, including register setup between its entry and call.
    guards, pairs, failures, loads = set(), set(), set(), {}
    for i, (pc, op, args) in enumerate(block):
        if op.startswith(("j", "ret", "call")):
            loads.clear()
        if op.startswith(("call", "jmp")) and BOUNDS.search(args):
            for prev, kind, _ in reversed(block[max(0, i-12):i]):
                if kind.startswith(("j", "ret", "call")):
                    break
                failures.add(prev)
            failures.add(pc)
        if "," not in args:
            continue
        dst, src = args.split(",", 1)
        src = src.strip()
        if op.startswith(("mov", "vmov")):
            if "[" in dst and src in loads and i - loads[src] <= 8:
                pairs.update((pc, block[loads[src]][0]))
            if "[" in src:
                loads[dst] = i
                continue
        loads.pop(dst, None)
    for i, (pc, op, args) in enumerate(block):
        if op.startswith("j") and not op.startswith("jmp"):
            target = re.match(r"(?:0x)?([0-9a-f]+)\b", args)
            if (target and int(target[1], 16) in failures) or BOUNDS.search(args):
                guards.add(pc)
                if i and block[i-1][1].startswith(("cmp", "test")):
                    guards.add(block[i-1][0])
    for pc, op, args in block:
        if pc not in wanted:
            continue
        if pc in guards:
            kind = "bounds_guard"
        elif (op.startswith("rep") and args.startswith("movs")) or (
                op.startswith(("call", "jmp")) and COPY.search(args)):
            kind = "copy"
        elif pc in pairs:
            kind = "copy_candidate"
        elif op.startswith(("j", "ret", "call")):
            kind = "control"
        elif "[" in args and not op.startswith(("lea", "nop")):
            kind = "memory_destination" if "[" in args.partition(",")[0] else "memory_source"
        else:
            kind = "other"
        result[pc] = (kind, (op + " " + args).strip())


def disassembly(binary, wanted):
    result, block = {}, []
    if not wanted or not shutil.which("objdump"):
        return result
    with subprocess.Popen(["objdump", "-d", "-w", "-C", "-M", "intel", "--no-show-raw-insn", binary],
                          stdout=subprocess.PIPE, text=True, errors="replace") as proc:
        for line in proc.stdout:
            if line.rstrip().endswith(">:"):
                if any(pc in wanted for pc, _, _ in block):
                    classify(block, wanted, result)
                block = []
            elif match := INS.match(line):
                block.append((int(match[1], 16), match[2], match[3].split("#")[0].strip()))
        classify(block, wanted, result)
        if proc.wait():
            raise RuntimeError("objdump failed")
    return result


def sites(binary, pcs, report, dest, period=None, simulated=None):
    asm = disassembly(binary, pcs)
    groups = defaultdict(Counter)
    total = pcs.total()
    rows = iter(pcs.most_common())
    with dest.open("w") as dst:
        while batch := list(itertools.islice(rows, 8192)):
            symbols = report.symbols(binary, [pc for pc, _ in batch])
            for pc, n in batch:
                kind, ins = asm.get(pc, ("unknown", None))
                if COPY.search(" ".join(symbols[pc])):
                    kind = "copy"
                row = dict(pc=hex(pc), frames=symbols[pc], assembly=ins, category=kind,
                           fraction=n / total if total else None)
                if simulated is None:
                    data = dict(samples=n)
                    if period:
                        data["estimated_instructions"] = n * period
                else:
                    data = dict(simulated[pc])
                groups[kind].update(data)
                write(dst, dict(row, **data))
    return dict(categories=groups, total=total)


def callgrind_data(path):
    # Only self costs. Call arcs carry cumulative costs for the next line.
    values = defaultdict(Counter)
    skip, pos, events, positions = False, 0, [], []
    with path.open(errors="replace") as src:
        for line in src:
            if line.startswith("positions:"):
                positions = line.split()[1:]
            elif line.startswith("events:"):
                events = line.split()[1:]
            elif line.startswith("calls="):
                skip = True
            elif line and line[0] in "*+-0123456789" and events:
                if not positions or positions[0] != "instr":
                    raise ValueError("Callgrind did not emit instruction addresses")
                fields = line.split()
                token = fields[0]
                if token != "*":
                    pos = (pos if token[0] in "+-" else 0) + int(token, 0)
                if skip:
                    skip = False
                    continue
                values[pos].update(dict(zip(events, map(int, fields[len(positions):]))))
    return values


def callgrind(args, cmd, env, expected, report):
    if not shutil.which("valgrind"):
        return dict(status="valgrind unavailable")
    path = args.output / "callgrind.out"
    run = ["valgrind", "--tool=callgrind", "--cache-sim=yes", "--dump-instr=yes",
           f"--callgrind-out-file={path}", *cmd]
    with (args.output / "callgrind.log").open("w") as log:
        code = subprocess.run(run, env=env, timeout=args.timeout, stderr=log).returncode
    if code != expected or not path.exists():
        raise SystemExit("Callgrind run failed or verdict changed, see callgrind.log")
    data = callgrind_data(path)
    if not data:
        raise SystemExit("empty Callgrind data")
    counts = Counter({pc: row["Ir"] for pc, row in data.items()})
    return dict(status="ok", unit="simulated guest events", **sites(
        cmd[0], counts, report, args.output / "callgrind.ndjson", simulated=data))


def allocations(args, cmd, env, expected, report):
    raw = args.output / "allocations.raw"
    options = dict(env, AITP_ALLOC_FILE=str(raw), AITP_ALLOC_PERIOD=str(args.alloc_period))
    if subprocess.run(cmd, env=options, timeout=args.timeout).returncode != expected:
        raise SystemExit("allocation pass verdict changed")
    record = struct.Struct("<36Q")
    cache, folded = {}, Counter()
    with raw.open("rb") as src, (args.output / "allocations.ndjson").open("w") as dst:
        while data := src.read(record.size * 4096):
            records = list(record.iter_unpack(data))
            cache.update(report.symbols(cmd[0], {pc for row in records for pc in row[4:]
                                                 if pc and pc not in cache}))
            for tid, size, weight, op, *pcs in records:
                frames = [s for pc in pcs if pc for s in cache[pc]]
                estimate = weight * args.alloc_period
                folded[";".join([f"tid={tid}", *reversed(frames)])] += estimate
                write(dst, dict(tid=tid, operation=["alloc", "zeroed", "realloc"][op],
                                requested_bytes=size, estimated_bytes=estimate, frames=frames))
    with (args.output / "allocations.folded").open("w") as dst:
        for stack, cost in folded.most_common():
            print(stack, cost, file=dst)
    return dict(unit="estimated requested bytes", period=args.alloc_period, total=folded.total())


def perf_field(data, field, env):
    cmd = ["perf", "script", "-i", data, "--ns", "-F", f"tid,time,{field}"]
    with subprocess.Popen(cmd, stdout=subprocess.PIPE, env=env, text=True) as p:
        for s in p.stdout:
            if not s.strip() or s.startswith("#"):
                continue
            m = re.match(r"\s*(?:\d+/)?(\d+)\s+(\d+)\.(\d+):\s+(?:0x)?([0-9a-fA-F]+)\b", s)
            if not m:
                raise ValueError(f"unrecognized perf script {field}: {s!r}")
            yield (int(m[1]), int(m[2])*10**9 + int(m[3].ljust(9, "0")), int(m[4], 16))
        if p.wait():
            raise ValueError("perf script failed for " + field)


def extents(node, path=""):
    if isinstance(node, dict):
        if node.get("address") and node.get("allocation_bytes"):
            start = node["address"]
            yield (start, start + node["allocation_bytes"], path)
        for k, v in node.items():
            if isinstance(v, (dict, list)):
                yield from extents(v, f"{path}.{k}" if path else k)
    elif isinstance(node, list):
        for child in node:
            yield from extents(child, path)


def table_for(addr, ranges):
    i = bisect_right(ranges, (addr, float("inf"))) - 1
    if i >= 0 and addr < ranges[i][1]:
        return ranges[i][2]


def attribute(memory, samples):
    shared, loaded = [], 0
    for rows in samples.values():
        rows.sort()
    # Resolve only against snapshots from this perf invocation. Freed/reused
    # addresses and transient objects cannot be identified with certainty.
    with memory.open("rb") as src:
        for line in src:
            if b'"event":"loaded"' in line:
                row = json.loads(line)
                loaded = row["mono_ns"]
                shared = sorted(extents({key: row.get(key) for key in ("slabs", "susz", "ndjson")}))
            elif b'"event":"tables"' in line:
                row = json.loads(line)
                rows = samples.get(row["tid"], [])
                left = bisect_left(rows, [row["start_mono_ns"]])
                right = bisect_left(rows, [row["end_mono_ns"]])
                if left == right:
                    continue
                before = sorted(extents(row.get("before_tables")))
                after = sorted(extents(row["tables"]))
                for sample in rows[left:right]:
                    ts, pc, addr = sample[:3]
                    sample[3] = row["line"]
                    if not addr:
                        continue
                    a, b = table_for(addr, before), table_for(addr, after)
                    if a and a == b:
                        sample[4:] = [a, "both_boundaries"]
                    elif a or b:
                        sample[4:] = [a or b, "one_boundary"] if not (a and b) else [None, "ambiguous"]
                    elif ts >= loaded and (name := table_for(addr, shared)):
                        sample[4:] = [name, "loaded_snapshot"]


def locality(args, cmd, env, expected, report, name, event):
    if not shutil.which("perf"):
        return dict(status="perf unavailable", event=event)
    out = args.output / name
    out.mkdir()
    data = out / "perf.data"
    opts = dict(env, AITP_ADDRESS_MAP="1", AITP_ATTR_DIR=str(out))
    # Generic cache and TLB events often only report IP. Never substitute IP
    # for a data address. Precise loads use a CPU-specific selectable event.
    with (out / "perf.log").open("w") as log:
        for address in (True, False):
            run = ["perf", "record", "--clockid", "mono", "-e", event,
                   "-c", str(args.miss_period), "-o", data]
            if address:
                run.append("-d")
            result = subprocess.run([*run, "--", *cmd], env=opts, stderr=log, timeout=args.timeout)
            memory = out / "memory.ndjson"
            if memory.exists():
                if result.returncode != expected:
                    raise SystemExit(f"locality verdict changed or perf failed: {name}")
                break
        else:
            return dict(status="event unavailable, see perf.log", event=event)
    samples = defaultdict(list)
    ips = perf_field(data, "ip", env)
    if address:
        for ip, addr in zip(ips, perf_field(data, "addr", env), strict=True):
            if ip[:2] != addr[:2]:
                raise ValueError("perf IP and data samples out of sync")
            samples[ip[0]].append([ip[1], ip[2], addr[2], None, None, "unknown" if addr[2] else "no_address"])
    else:
        for tid, ts, pc in ips:
            samples[tid].append([ts, pc, 0, None, None, "no_address"])
    attribute(memory, samples)
    symbols = report.symbols(cmd[0], {s[1] for rows in samples.values() for s in rows})
    tables, quality = Counter(), Counter()
    with (out / "locality.ndjson").open("w") as dst:
        for tid, rows in samples.items():
            for ts, pc, addr, line, table, method in rows:
                tables[table or "?"] += 1
                quality[method] += 1
                write(dst, dict(event=event, tid=tid, mono_ns=ts, pc=hex(pc),
                                data_address=hex(addr) if addr else None, frames=symbols[pc],
                                line=line, table=table, attribution=method))
    return dict(status="ok", event=event, samples=tables.total(), period=args.miss_period,
                tables=tables, attribution=quality)
