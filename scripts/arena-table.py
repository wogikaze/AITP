"""Render the local Arena comparison as Markdown on stdout."""
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
data = json.loads((ROOT / "profiling/raw/arena-local-latest.json").read_text())["checkers"]
tests = [t for t in data["aitp"]["tests"] if all(t in data[c]["tests"] for c in data)]
large = [t for t in data["aitp"]["large"] if t in tests]
small = [t for t in tests if t not in large]
competitors = sorted(set(data) - {"aitp", "aitp4"})


def ratio(value, best):
    mark = "✅" if value < best else "❌" if value > best else "＝"
    return f"{mark} {value / best:.3f}×"


def stats(names):
    """AITP's and the best competitors' wall total and peak RSS over `names`."""
    results = {}
    for checker in ["aitp", *competitors]:
        rows = [data[checker]["tests"][name] for name in names]
        if all(r["correctness"] == "correct" for r in rows):
            results[checker] = (sum(r["wall_s"] for r in rows),
                                max(r["rss_bytes"] for r in rows))
    wall, rss = results.pop("aitp")
    fastest, speed = min((v[0], k) for k, v in results.items())
    lowest, memory = min((v[1], k) for k, v in results.items())
    return wall, rss, fastest, speed, lowest, memory


def badness(names):
    """Sort key putting AITP's worst time ratio, then worst RSS ratio, first."""
    wall, rss, fastest, _, lowest, _ = stats(names)
    return (-wall / fastest, -rss / lowest)


def row(label, names):
    wall, rss, fastest, speed, lowest, memory = stats(names)
    scale, unit = (1000, "ms") if wall < 1 else (1, "s")
    print(f"| {label} | {wall*scale:.3f} {unit} | {fastest*scale:.3f} {unit} ({speed}) "
          f"| {ratio(wall, fastest)} | {rss/2**20:.3f} MiB "
          f"| {lowest/2**20:.3f} MiB ({memory}) | {ratio(rss, lowest)} |")


def header():
    print("| 分野/name | AITP time | min time | AITP比 | AITP RSS | min RSS | AITP比 |")
    print("| :--- | ---: | ---: | ---: | ---: | ---: | ---: |")


print("""# Arena の時間と最大 RSS

[2026-12-16 に同一機で、全チェッカーをテストごとに交互に実行した計測](2026-12-16-arena-interleaved.md)（`scripts/arena-interleaved.py`、計測自体は lka.py の `run_checker_on_test`）を使用。AITP は rev `73b3b13`。計測中は同一機上の他プロセスで load average が約 30（終盤は 8 前後）あり、絶対値は上振れを含むが、各テストは全チェッカーが続けて測られるので同じ条件で比較できる。lean4lean / official / official-nightly は遅く、どの行でも最小にならないため、テスト一覧の先頭 65 件（bugs・corner-cases・cedar・init・init-prelude・other と perf の先頭 10 件）のみ交互計測に含め、残りは 2026-12-14 の値のまま。AITP比は **AITP ÷ 他チェッカーの最小値**。分野別・ケース別の行は、時間の AITP比が悪い順（同じなら RSS の AITP比が悪い順）に並べた。✅ は AITP の方が小さく、❌ は大きい。＝ は同値。判定には丸め前の値を使う。

各行の全ケースに正解した外部チェッカーから、時間と RSS の最小値を別々に選んだ。AITP の4スレッド版は比較対象外。分野別の時間は経過時間の合計、RSS はピークの最大値。各ケースの計測は1回。

[生データ](raw/arena-local-latest.json)から `python3 scripts/arena-table.py > profiling/arena-table.md` で再生成できる。

## 集計と大規模ケース
""")
header()
for label, names in [("全体", tests), ("小規模", small), ("大規模", large)]:
    row(f"{label}（{len(names)}件）", names)
groups = sorted({t.split("/")[0] for t in small},
                key=lambda g: badness([t for t in small if t.split("/")[0] == g]))
for group in groups:
    names = [t for t in small if t.split("/")[0] == group]
    row(f"{group}（{len(names)}件）", names)
for name in sorted(large, key=lambda t: badness([t])):
    row(name, [name])
for group in groups:
    print(f"\n## {group}\n")
    header()
    for name in sorted((t for t in small if t.split("/")[0] == group), key=lambda t: badness([t])):
        row(name, [name])
