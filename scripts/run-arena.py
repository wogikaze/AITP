#!/usr/bin/env python3
"""Run AITP on a Lean Kernel Arena archive and report results like arena.lean-lang.org.

Results are written to a TSV file, summarised on the terminal (checker row and
per-group test table) and rendered as an HTML page resembling the arena's
checker page. Each run's output, with AITP's progress diagnostics, is kept in a
log file that the HTML page shows when a test row is clicked.

Use --render-only to redraw the report from an existing TSV, --merge to rerun
some tests and keep the other results, and --import CASE=LOG to record a run
made by hand (its stderr, optionally ending with GNU time's "%es %MKB exit=%x").
"""

import argparse
from collections import Counter
import csv
from datetime import datetime, timezone
from fnmatch import fnmatchcase
import html
import os
from pathlib import Path
import re
import resource
import shutil
import signal
import subprocess
import sys
import tempfile
import threading
import time
import unicodedata

VERDICT_ICON = {"accept": "👍", "reject": "✋"}
RESULT_ICON = {
    "accept": "👍", "reject": "✋", "decline": "🚫", "error": "💥", "timeout": "⌛",
    "missing": "⬜",
}
# Tests larger than the downloadable archive live beside the AITP checkout.
DEFAULT_ARENA_REPO = Path(__file__).resolve().parents[2] / "lean-kernel-arena"
PROGRESS = re.compile(r"^\[aitp (\d+)s\] ")
GNU_TIME = re.compile(r"^(\d+(?:\.\d+)?)s (\d+)KB exit=(-?\d+)$")
SUMMARY = re.compile(r"^\[aitp summary\] ([\d.]+)s, (\d+) declarations, peak rss (\d+) MB")


def measure(command, timeout, log_path, env=None, memory_limit=None):
    """Run a command with its output in log_path; return
    (exit code or None on timeout, seconds, peak RSS bytes)."""

    def limit_memory():
        if memory_limit:
            resource.setrlimit(resource.RLIMIT_AS, (memory_limit, memory_limit))

    log_path.parent.mkdir(parents=True, exist_ok=True)
    # Prefer GNU time: this process's own RSS would otherwise leak into
    # wait4's ru_maxrss for the child (the hiwater mark survives fork/exec
    # in the signal struct), inflating small tests to a ~13 MB floor.
    # The rlimit path keeps the wait4 route because the limit must be
    # applied between fork and exec.
    if memory_limit is None and Path("/usr/bin/time").is_file():
        time_path = log_path.with_suffix(".time")
        with log_path.open("wb") as log:
            start = time.monotonic()
            cmd = ["/usr/bin/time", "-f", "%e %U %S %M %x", "-o", str(time_path)] + command
            process = subprocess.Popen(cmd, stdout=log, stderr=subprocess.STDOUT, env=env,
                                       start_new_session=True)

            def kill_group():
                try:
                    os.killpg(os.getpgid(process.pid), signal.SIGKILL)
                except (ProcessLookupError, PermissionError):
                    pass

            timer = threading.Timer(timeout, kill_group)
            timer.start()
            try:
                process.wait()
            finally:
                timer.cancel()
            elapsed = time.monotonic() - start
        timed_out = elapsed >= timeout and process.returncode < 0
        exit_code, rss = process.returncode, None
        try:
            parts = time_path.read_text(encoding="utf-8").strip().splitlines()[-1].split()
            exit_code, rss = int(parts[4]), int(parts[3]) * 1024
        except (OSError, ValueError, IndexError):
            pass
        return None if timed_out else exit_code, elapsed, rss

    with log_path.open("wb") as log:
        start = time.monotonic()
        process = subprocess.Popen(command, stdout=log, stderr=subprocess.STDOUT, env=env,
                                   preexec_fn=limit_memory)
        timer = threading.Timer(timeout, process.kill)
        timer.start()
        try:
            # wait4 reaps the child and reports its own resource usage.
            _, status, usage = os.wait4(process.pid, 0)
        finally:
            timer.cancel()
        elapsed = time.monotonic() - start
        process.returncode = os.waitstatus_to_exitcode(status)
    timed_out = elapsed >= timeout and process.returncode < 0
    # Linux reports ru_maxrss in KiB.
    return None if timed_out else process.returncode, elapsed, usage.ru_maxrss * 1024


def read_log(path):
    try:
        return Path(path).read_text(encoding="utf-8", errors="replace")
    except OSError:
        return ""


def log_verdict_line(text):
    """The checker's own last line: its verdict, or the error it stopped on."""
    lines = [line for line in text.splitlines() if line.strip()]
    for line in reversed(lines):
        if not line.startswith(("[aitp", "Command ", "timeout:", "  ")) and not GNU_TIME.match(line):
            return line
    return lines[-1] if lines else ""


def condense_log(text, limit=120):
    """The log without most progress lines: one per minute plus the last three."""
    lines = text.splitlines()
    progress = [i for i, line in enumerate(lines) if PROGRESS.match(line)]
    keep = set(progress[-3:])
    minute = -1
    for i in progress:
        current = int(PROGRESS.match(lines[i]).group(1)) // 60
        if current != minute:
            minute = current
            keep.add(i)
    progress = set(progress)
    kept = [line for i, line in enumerate(lines) if i not in progress or i in keep]
    if len(kept) > limit:
        kept = [f"… {len(kept) - limit} earlier lines in the full log"] + kept[-limit:]
    return "\n".join(kept)


def format_time(seconds):
    """Format like the arena: 35.4 ms, 7.37 s, 2.45 min."""
    if seconds is None:
        return "—"
    if seconds < 1:
        return f"{seconds * 1000:.3g} ms"
    if seconds < 60:
        return f"{seconds:.3g} s" if seconds < 100 else f"{seconds:.0f} s"
    return f"{seconds / 60:.3g} min"


def format_size(size):
    """Format like the arena: 0 B, 101.1 MB, 1.4 GB."""
    if size is None:
        return "—"
    if size == 0:
        return "0 B"
    for unit in ("B", "KB", "MB"):
        if size < 1000:
            return f"{size:.1f} {unit}"
        size /= 1000
    return f"{size:.1f} GB"


def plural(count):
    return f"{count} test" if count == 1 else f"{count} tests"


class Result:
    def __init__(self, case, expected, outcome, code, seconds, rss, diagnostic, log=""):
        self.log = log
        self.case = case
        self.expected = expected
        self.outcome = outcome
        self.code = code
        self.seconds = seconds
        self.rss = rss
        self.diagnostic = diagnostic
        # Arena test names drop the good/ or bad/ directory and the extension.
        name = Path(case).with_suffix("").as_posix().split("/", 1)[-1]
        self.group, _, self.name = name.rpartition("/")

    @property
    def verdict(self):
        """✅ correct, ❌ wrong, 🚫 declined (crashes and timeouts count as declined),
        or ⬜ missing when a large test has not been built."""
        if self.outcome == "missing":
            return "missing"
        if self.outcome == self.expected:
            return "correct"
        if self.outcome in VERDICT_ICON:
            return "wrong"
        return "declined"

    @property
    def timed(self):
        return self.outcome not in ("timeout", "missing")


def yaml_field(path, key):
    """Read a top-level scalar from a test declaration without a YAML parser."""
    for line in path.read_text(encoding="utf-8").splitlines():
        if line.startswith(f"{key}:"):
            return line.split(":", 1)[1].strip()
    return None


def large_tests(repo, suite):
    """Tests declared in the arena repository but missing from the archive:
    (expected, built file or None, case name, timeout)."""
    tests = []
    for declaration in sorted((repo / "tests").glob("*.yaml")):
        name = declaration.stem
        if (suite / "good" / f"{name}.ndjson").exists() or (suite / "bad" / f"{name}.ndjson").exists():
            continue
        if yaml_field(declaration, "multiple") == "true" or yaml_field(declaration, "dir"):
            continue
        expected = yaml_field(declaration, "outcome")
        if expected not in VERDICT_ICON:
            continue
        built = repo / "_build" / "tests" / f"{name}.ndjson"
        timeout = float(yaml_field(declaration, "timeout") or 0) or None
        tests.append((expected, built if built.exists() else None, f"large/{name}.ndjson", timeout))
    return tests


def run_suite(args, measure_case=measure):
    cases = {
        expected: sorted((args.suite / directory).rglob("*.ndjson"))
        for directory, expected in (("good", "accept"), ("bad", "reject"))
    }
    if not all(cases.values()):
        sys.exit("suite must contain both good/ and bad/ NDJSON cases")
    if not args.checker.is_file():
        sys.exit("checker binary not found")
    args.output.parent.mkdir(parents=True, exist_ok=True)
    results = []
    selected = [
        (expected, path, path.relative_to(args.suite).as_posix(), args.timeout)
        for expected, paths in cases.items()
        for path in paths
    ]
    if args.arena_repo and (args.arena_repo / "tests").is_dir():
        selected += large_tests(args.arena_repo, args.suite)
    selected = [
        entry for entry in selected
        if not any(fnmatchcase(entry[2], pattern) for pattern in args.skip)
        and (not args.only or any(fnmatchcase(entry[2], pattern) for pattern in args.only))
    ]
    with args.output.open("w", newline="", encoding="utf-8", buffering=1) as output:
        writer = csv.writer(output, delimiter="\t")
        writer.writerow(COLUMNS)
        env = dict(os.environ, AITP_DIAG=args.diag) if args.diag else None
        memory_limit = int(args.memory_limit * 1e9) if args.memory_limit else None
        for index, (expected, path, case, timeout) in enumerate(selected, 1):
            if path is None:
                diagnostic = "not built (run lka.py build-test in the arena repository)"
                result = Result(case, expected, "missing", "", None, None, diagnostic)
                writer.writerow(row_of(result))
                results.append(result)
                continue
            if sys.stderr.isatty():
                print(f"\r\033[K[{index}/{len(selected)}] {case}", end="", file=sys.stderr)
            timeout = timeout or args.timeout
            log = log_path(args.logs, case)
            if env is not None:
                env["AITP_DIAG_LOG"] = str(log.with_suffix(".diag.ndjson"))
            code, seconds, rss = measure_case([args.checker.resolve(), path], timeout, log, env,
                                         memory_limit)
            diagnostic = log_verdict_line(read_log(log))
            if code is None:
                code, outcome = "", "timeout"
                diagnostic = f"exceeded {timeout:g}s; last: {diagnostic}"
            else:
                outcome = {0: "accept", 1: "reject", 2: "decline"}.get(code, "error")
            result = Result(case, expected, outcome, code, seconds, rss, diagnostic, str(log))
            writer.writerow(row_of(result))
            results.append(result)
    if sys.stderr.isatty():
        print("\r\033[K", end="", file=sys.stderr)
    return results


COLUMNS = ("case", "expected", "outcome", "exit_code", "seconds", "max_rss_bytes",
           "diagnostic", "log")


def row_of(r):
    return (r.case, r.expected, r.outcome, r.code,
            "" if r.seconds is None else f"{r.seconds:.4f}", "" if r.rss is None else r.rss,
            r.diagnostic, r.log)


def log_path(logs, case):
    return logs / (Path(case).with_suffix("").as_posix().replace("/", "__") + ".log")


def load_results(path):
    with path.open(newline="", encoding="utf-8") as source:
        rows = csv.DictReader(source, delimiter="\t")
        return [
            Result(
                row["case"], row["expected"], row["outcome"], row["exit_code"],
                float(row["seconds"]) if row.get("seconds") else None,
                int(row["max_rss_bytes"]) if row.get("max_rss_bytes") else None,
                row["diagnostic"], row.get("log") or "",
            )
            for row in rows
        ]


def save_results(results, path):
    with path.open("w", newline="", encoding="utf-8") as output:
        writer = csv.writer(output, delimiter="\t")
        writer.writerow(COLUMNS)
        writer.writerows(row_of(r) for r in results)


def merge(old, new):
    """Old results with the cases in new replaced, keeping the old order."""
    fresh = {r.case: r for r in new}
    merged = [fresh.pop(r.case, r) for r in old]
    return merged + list(fresh.values())


def import_log(spec, logs, expected_of):
    """A Result from a run made by hand: CASE=LOG, the log being its stderr."""
    case, _, source = spec.partition("=")
    if not source:
        sys.exit(f"--import expects CASE=LOG, got {spec}")
    text = read_log(source)
    if not text:
        sys.exit(f"cannot read {source}")
    log = log_path(logs, case)
    log.parent.mkdir(parents=True, exist_ok=True)
    if Path(source).resolve() != log.resolve():
        shutil.copyfile(source, log)
    code = seconds = rss = None
    declarations = None
    for line in text.splitlines():
        if m := GNU_TIME.match(line):
            seconds, rss, code = float(m.group(1)), int(m.group(2)) * 1024, int(m.group(3))
        elif m := SUMMARY.match(line):
            declarations = int(m.group(2))
            if seconds is None:
                seconds, rss = float(m.group(1)), int(m.group(3)) * 1000**2
    # GNU time prints exit=0 after a signal; its own lines say what happened.
    if m := re.search(r"Command exited with non-zero status (\d+)", text):
        code = int(m.group(1))
    if m := re.search(r"Command terminated by signal (\d+)", text):
        code = -int(m.group(1))
    diagnostic = log_verdict_line(text)
    if code is None:
        code = 0 if declarations is not None and "line " not in diagnostic else 1
    outcome = {0: "accept", 1: "reject", 2: "decline"}.get(code, "error")
    if outcome == "accept" and not diagnostic.startswith("checked ") and declarations:
        diagnostic = f"checked {declarations} declaration(s)"
    return Result(case, expected_of(case), outcome, code, seconds, rss, diagnostic, str(log))


def tally(results):
    """Counts per expected outcome, in arena order: ✋ then 👍."""
    counts = Counter((r.expected, r.verdict) for r in results)
    return {
        expected: [counts[expected, v] for v in ("correct", "wrong", "declined")]
        for expected in ("reject", "accept")
    }


def groups(results):
    """Top-level tests first, then directories, as on the arena."""
    top = sorted((r for r in results if not r.group), key=lambda r: r.name)
    named = {}
    for r in results:
        if r.group:
            named.setdefault(r.group, []).append(r)
    return top, {g: sorted(rs, key=lambda r: r.name) for g, rs in sorted(named.items())}


def group_totals(members):
    passed = sum(r.verdict == "correct" for r in members)
    timed = [r for r in members if r.timed and r.seconds is not None]
    seconds = sum(r.seconds for r in timed) if timed else None
    rss = max((r.rss for r in timed if r.rss is not None), default=None)
    return passed, seconds, rss


# --- terminal -----------------------------------------------------------------

def width(text):
    total = 0
    for char in text:
        if char == "️" or unicodedata.combining(char):
            continue
        wide = unicodedata.east_asian_width(char) in "WF" or char == "⏱"
        total += 2 if wide else 1
    return total


def pad(text, size, right=False):
    gap = " " * max(size - width(text), 0)
    return gap + text if right else text + gap


def table(rows, align):
    sizes = [max(width(row[i]) for row in rows) for i in range(len(rows[0]))]
    return [
        "  ".join(pad(cell, sizes[i], align[i] == "r") for i, cell in enumerate(row)).rstrip()
        for row in rows
    ]


def print_report(results, checker_name, details):
    counts = tally(results)
    timed = [r for r in results if r.timed and r.seconds is not None]
    total = sum(r.seconds for r in timed)
    peak = max((r.rss for r in timed if r.rss is not None), default=None)
    print()
    print("Checkers")
    missing = sum(r.verdict == "missing" for r in results)
    rows = [
        ["Checker", "✋ ✅", "❌", "🚫", "👍 ✅", "❌", "🚫", "⬜", "⏱ total", "🧠 peak"],
        [checker_name, *map(str, counts["reject"]), *map(str, counts["accept"]), str(missing),
         format_time(total), format_size(peak)],
    ]
    for line in table(rows, "lrrrrrrrrr"):
        print("  " + line)
    print()
    print("Tests")
    top, named = groups(results)
    rows = [["Test", "Expected", "Result", "⏱", "🧠"]]

    def test_row(r, indent=""):
        return [
            indent + r.name, VERDICT_ICON[r.expected], RESULT_ICON[r.outcome],
            format_time(r.seconds if r.timed else None), format_size(r.rss if r.timed else None),
        ]

    for r in top:
        rows.append(test_row(r))
    for group, members in named.items():
        passed, seconds, rss = group_totals(members)
        rows.append([f"{group}/ ({plural(len(members))})", "", str(passed),
                     format_time(seconds), format_size(rss)])
        expand = details or group == "perf"
        for r in members:
            if expand or r.verdict != "correct":
                rows.append(test_row(r, "  "))
    for line in table(rows, "lccrr"):
        print("  " + line)
    print()
    print("✅ correct  ❌ wrong  🚫 declined (💥 crash and ⌛ timeout count as declined)"
          "  ⬜ large test not built yet")


# --- HTML -------------------------------------------------------------------------

STYLE = """
:root { color-scheme: light dark; --bg: #ffffff; --fg: #1f2328; --muted: #656d76;
  --line: #d0d7de; --head: #f6f8fa; --good: #dafbe1; --bad: #ffebe9; --warn: #fff8c5; }
@media (prefers-color-scheme: dark) { :root { --bg: #0d1117; --fg: #e6edf3;
  --muted: #8d96a0; --line: #30363d; --head: #161b22; --good: #12361f;
  --bad: #4c1d1d; --warn: #3b2f0b; } }
* { box-sizing: border-box; }
body { margin: 0; background: var(--bg); color: var(--fg);
  font: 15px/1.5 system-ui, -apple-system, "Segoe UI", sans-serif; }
main { max-width: 980px; margin: 0 auto; padding: 24px 16px 48px; }
h1 { font-size: 1.6rem; margin: 0 0 4px; }
h2 { font-size: 1.15rem; margin: 32px 0 8px; }
.meta, footer { color: var(--muted); font-size: .9rem; }
.cards { display: grid; grid-template-columns: repeat(auto-fit, minmax(220px, 1fr));
  gap: 12px; margin-top: 20px; }
.card { border: 1px solid var(--line); border-radius: 8px; padding: 12px 16px; }
.card h3 { margin: 0 0 6px; font-size: .95rem; font-weight: 600; }
.card .counts { font-size: 1.25rem; font-variant-numeric: tabular-nums; }
.scroll { overflow-x: auto; }
table { border-collapse: collapse; width: 100%; font-variant-numeric: tabular-nums; }
th, td { padding: 4px 10px; border-bottom: 1px solid var(--line); text-align: left;
  white-space: nowrap; }
th { background: var(--head); position: sticky; top: 0; }
td.num, th.num { text-align: right; }
td.icon, th.icon { text-align: center; }
tr.group td { background: var(--head); font-weight: 600; cursor: pointer; }
tr.group td:first-child::before { content: "▸ "; color: var(--muted); }
tr.group.open td:first-child::before { content: "▾ "; }
tr.member td:first-child { padding-left: 28px; }
tr.member.hidden { display: none; }
tr.wrong td { background: var(--bad); }
tr.declined td { background: var(--warn); }
tr.missing td { color: var(--muted); }
td.diag { color: var(--muted); font-size: .85rem; max-width: 360px; overflow: hidden;
  text-overflow: ellipsis; }
footer { margin-top: 32px; }
tr.has-log td:first-child { cursor: pointer; text-decoration: underline dotted; }
tr.logrow.hidden { display: none; }
tr.logrow td { white-space: normal; background: var(--head); }
tr.logrow pre { margin: 4px 0 8px; max-height: 480px; overflow: auto; font-size: .78rem;
  line-height: 1.35; white-space: pre; }
.loghead { color: var(--muted); font-size: .8rem; }
tr.group-summary label { cursor: pointer; display: block; }
tr.group-summary .group-toggle { display: none; }
tbody.group:not(:has(.group-toggle:checked)) tr:not(.group-summary) { display: none; }
tr.group-summary .group-arrow::before { content: "▸ "; }
tbody.group:has(.group-toggle:checked) .group-arrow::before { content: "▾ "; }
td.group-member { padding-left: 2.4em; }
.bg-success { background-color: #d4edda !important; }
.bg-error { background-color: #f8d7da !important; }
.bg-warning { background-color: #fff3cd !important; }
th.spacer-col, td.spacer-col { width: 100%; }
.text-muted { color: var(--muted); }
"""

# Extra rules layered on top of the arena's own stylesheet when it is found
# in a lean-kernel-arena checkout (so local reports render like
# arena.lean-lang.org); the log expansion rows are our local addition.
EXTRA_CSS = """
tr.has-log td:first-child { cursor: pointer; text-decoration: underline dotted; }
tr.logrow.hidden { display: none; }
tr.logrow td { white-space: normal; background: var(--bg-secondary-color, #f3f3f6); }
tr.logrow pre { margin: 4px 0 8px; max-height: 480px; overflow: auto; font-size: .78rem;
  line-height: 1.35; white-space: pre; }
.loghead { color: var(--color-grey, #888); font-size: .8rem; }
td.diag { max-width: 360px; overflow: hidden; text-overflow: ellipsis; }
"""


def arena_css():
    """Inline the arena site's chota + custom CSS when a checkout is found."""
    for root in (DEFAULT_ARENA_REPO, Path(__file__).resolve().parents[2] / "lean-kernel-arena"):
        static = root / "templates" / "static"
        chota, style = static / "chota.min.css", static / "style.css"
        if chota.is_file() and style.is_file():
            custom = style.read_text(encoding="utf-8")
            custom = "\n".join(
                line for line in custom.splitlines() if not line.startswith("@import")
            )
            return (
                "@import url('https://cdnjs.cloudflare.com/ajax/libs/juliamono/0.051/juliamono.css');\n"
                + chota.read_text(encoding="utf-8")
                + "\n"
                + custom
                + EXTRA_CSS
            )
    return STYLE

SCRIPT = """
document.querySelectorAll('tr.has-log').forEach(function (row) {
  row.addEventListener('click', function () {
    document.getElementById(row.dataset.log).classList.toggle('hidden');
  });
});
"""


def write_html(results, path, checker_name, checker_path):
    """Render a checker page mirroring arena.lean-lang.org/checker/<name>/."""
    counts = tally(results)
    missing = sum(r.verdict == "missing" for r in results)
    timed = [r for r in results if r.timed and r.seconds is not None]
    total = sum(r.seconds for r in timed)
    peak = max((r.rss for r in timed if r.rss is not None), default=None)
    e = html.escape

    def bg_class(r):
        return {"correct": "bg-success", "wrong": "bg-error"}.get(r.verdict, "bg-warning")

    rows_made = [0]

    def test_row(r, group=None):
        classes = []
        attrs = ""
        if group is not None:
            classes.append("group-member")
        text = read_log(r.log) if r.log else ""
        log_row = ""
        if text.strip():
            rows_made[0] += 1
            ident = f"log{rows_made[0]}"
            classes.append("has-log")
            attrs += f' data-log="{ident}"'
            link = os.path.relpath(Path(r.log).resolve(), path.parent.resolve())
            log_row = (
                f'<tr class="logrow hidden" id="{ident}"><td colspan="7">'
                f'<div class="loghead">log · <a href="{e(link)}">full log</a> '
                f"({format_size(len(text.encode()))})</div>"
                f"<pre>{e(condense_log(text))}</pre></td></tr>"
            )
        name_cell = (
            f'<td class="group-member" title="{e(r.case)}">{e(r.name)}</td>'
            if group is not None
            else f'<td title="{e(r.case)}">{e(r.name)}</td>'
        )
        return (
            f'<tr id="test-{e(r.case)}" class="{" ".join(classes)}"{attrs}>{name_cell}'
            f'<td class="spacer-col"></td>'
            f'<td class="text-center">{VERDICT_ICON[r.expected]}</td>'
            f'<td class="text-center {bg_class(r)}" title="exit {e(str(r.code))}">'
            f"{RESULT_ICON[r.outcome]}</td>"
            f'<td class="text-right">{format_time(r.seconds if r.timed else None)}</td>'
            f'<td class="text-right">{format_size(r.rss if r.timed else None)}</td>'
            f'<td class="diag" title="{e(r.diagnostic)}">{e(r.diagnostic)}</td></tr>'
            + log_row
        )

    top, named = groups(results)
    bodies = ["<tbody>\n" + "\n".join(test_row(r) for r in top) + "\n</tbody>"]
    for group, members in named.items():
        passed, seconds, rss = group_totals(members)
        wrong_acc = sum(r.verdict == "wrong" and r.expected == "reject" for r in members)
        wrong_rej = sum(r.verdict == "wrong" and r.expected == "accept" for r in members)
        declined = sum(r.verdict == "declined" for r in members)
        summary_cls = (
            "bg-success" if not (wrong_acc or wrong_rej or declined)
            else "bg-error" if (wrong_acc or wrong_rej) else "bg-warning"
        )
        checked = " checked" if group == "perf" else ""
        rows = [
            f'<tr class="group-summary"><td><label title="Click to show the individual tests">'
            f'<input type="checkbox" class="group-toggle"{checked}><span class="group-arrow"></span>'
            f'{e(group)}/ <span class="text-muted">({plural(len(members))})</span></label></td>'
            f'<td class="spacer-col"></td><td class="text-center"></td>'
            f'<td class="text-center {summary_cls}"><span title="{passed} correct, '
            f"{wrong_acc} wrongly accepted, {wrong_rej} wrongly rejected, "
            f'{declined} declined or crashed">{passed}</span></td>'
            f'<td class="text-right">{format_time(seconds)}</td>'
            f'<td class="text-right">{format_size(rss)}</td><td></td></tr>'
        ]
        rows.extend(test_row(r, group) for r in members)
        bodies.append(f'<tbody class="group">\n' + "\n".join(rows) + "\n</tbody>")

    def card(title, values, spans):
        body = " ".join(
            f'<span title="{label}">{n}&nbsp;{icon}</span>' for n, icon, label in zip(values, spans[0], spans[1])
        )
        return (
            f'<div class="col-4"><div class="card"><header>{title}</header>'
            f'<p class="is-center" style="font-size: 2rem; gap: 0.75em;">{body}</p></div></div>'
        )

    corner = [r for r in results if r.group == "corner-cases"]
    if missing:
        third = (
            '<div class="col-4"><div class="card"><header>Not built yet</header>'
            f'<p class="is-center" style="font-size: 2rem; gap: 0.75em;">'
            f'<span title="Large tests not built yet">{missing}&nbsp;⬜</span></p></div></div>'
        )
    elif corner:
        ok = sum(r.verdict == "correct" for r in corner)
        bad = sum(r.verdict == "declined" for r in corner)
        third = card(
            "Corner cases (no outcome prescribed)",
            [ok, bad],
            [("✅", "🚫"), ("Accepted or rejected", "Declined to process, crashed or timed out")],
        )
    else:
        third = (
            '<div class="col-4"><div class="card"><header>Corner cases (no outcome prescribed)</header>'
            '<p class="is-center" style="font-size: 2rem; gap: 0.75em;">'
            '<span title="Accepted or rejected">0&nbsp;✅</span> '
            '<span title="Declined to process, crashed or timed out">0&nbsp;🚫</span></p></div></div>'
        )

    generated = datetime.now(timezone.utc).strftime("%Y-%m-%d %H:%M:%S UTC")
    page = f"""<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="UTF-8">
<meta name="viewport" content="width=device-width, initial-scale=1.0">
<title>{e(checker_name)} - Lean Kernel Arena</title>
<style>{arena_css()}</style>
</head>
<body>
<div class="container">
<header class="is-center">
<h1><a href="../../">Lean Kernel Arena</a> / {e(checker_name)}</h1>
</header>
<main>
<section>
<header><h2>Checker &quot;{e(checker_name)}&quot;</h2></header>
<p><strong>Language:</strong> Rust · <strong>Binary:</strong> <code>{e(str(checker_path))}</code>
 · <strong>Tests:</strong> {len(results)} · <strong>⏱ total:</strong> {format_time(total)}
 · <strong>🧠 peak:</strong> {format_size(peak)} · <strong>Generated:</strong> {generated} (local run)</p>
<div class="row">
{card("Soundness (rightfully rejected tests)", counts["reject"], [("✅", "❌", "🚫"), ("Correctly rejected", "Wrongly accepted (unsound)", "Declined to process, crashed or timed out")])}
{card("Completeness (rightfully accepted tests)", counts["accept"], [("✅", "❌", "🚫"), ("Correctly accepted", "Wrongly rejected (incomplete)", "Declined to process, crashed or timed out")])}
{third}
</div>
<div style="overflow-x:auto">
<table class="striped">
<thead><tr><th>Test</th><th class="spacer-col"></th><th class="text-center">Expected</th>
<th class="text-center">Result</th><th class="text-right">⏱️</th><th class="text-right">🧠</th>
<th>Diagnostic</th></tr></thead>
{chr(10).join(bodies)}
</table>
</div>
</section>
</main>
<footer>👍 accept · ✋ reject · 🚫 declined · 💥 crash · ⌛ timeout · ⬜ large test not
built yet. Crashes and timeouts count as declined. Click a group to expand it, and a test to
show its log. Local run of scripts/run-arena.py.</footer>
</div>
<script>{SCRIPT}</script>
</body>
</html>
"""
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(page, encoding="utf-8")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("suite", type=Path)
    parser.add_argument("--checker", type=Path, default=None,
                        help="checker binary (default: musl build if present, else target/release/aitp)")
    parser.add_argument("--name", default="aitp", help="checker name shown in the report")
    parser.add_argument("--output", type=Path, default=Path("target/arena/results.tsv"))
    parser.add_argument("--html", type=Path, default=Path("target/arena/report.html"))
    parser.add_argument("--skip", action="append", default=[], metavar="PATTERN",
                        help="skip cases matching a pattern such as 'large/mathlib*'")
    parser.add_argument("--only", action="append", default=[], metavar="PATTERN",
                        help="run only cases matching a pattern such as 'large/*'")
    parser.add_argument("--arena-repo", type=Path, default=DEFAULT_ARENA_REPO,
                        help="lean-kernel-arena checkout providing the large tests")
    parser.add_argument("--no-large", action="store_true", help="leave out the large tests")
    parser.add_argument("--timeout", type=float, default=360)
    parser.add_argument("--details", action="store_true", help="list every test on the terminal")
    parser.add_argument("--render-only", action="store_true",
                        help="redraw the report from an existing TSV without running tests")
    parser.add_argument("--merge", action="store_true",
                        help="keep the results of tests not run this time from the existing TSV")
    parser.add_argument("--import", dest="imports", action="append", default=[],
                        metavar="CASE=LOG", help="record a run made by hand, e.g. "
                        "large/mathlib.ndjson=target/arena/logs/mathlib.err")
    parser.add_argument("--logs", type=Path, default=Path("target/arena/logs/cases"),
                        help="directory for each test's log")
    parser.add_argument("--diag", default="basic",
                        help="AITP_DIAG level for the runs (off, basic, detailed, trace)")
    parser.add_argument("--memory-limit", type=float, metavar="GB",
                        help="address-space limit per run, so a runaway test fails alone")
    args = parser.parse_args()
    if args.checker is None:
        musl = Path("target/x86_64-unknown-linux-musl/release/aitp")
        args.checker = musl if musl.is_file() else Path("target/release/aitp")
    if args.no_large:
        args.arena_repo = None
    previous = load_results(args.output) if args.output.exists() else []
    if args.render_only or args.imports:
        results = previous
    else:
        results = run_suite(args)
        if args.merge:
            results = merge(previous, results)
    if args.imports:
        expected = {r.case: r.expected for r in results}
        imported = [import_log(spec, args.logs, lambda c: expected.get(c, "accept"))
                    for spec in args.imports]
        results = merge(results, imported)
    if args.merge or args.imports:
        save_results(results, args.output)
    print_report(results, args.name, args.details)
    write_html(results, args.html, args.name, args.checker)
    print(f"HTML report: {args.html}")
    return int(any(r.verdict != "correct" for r in results))


if __name__ == "__main__":
    raise SystemExit(main())
