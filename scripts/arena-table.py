"""Render the Arena comparison as Markdown on stdout."""
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
LOCAL = ROOT / "profiling/raw/arena-local-latest.json"
GCP = ROOT / "profiling/raw/arena-gcp-large.json"

local = json.loads(LOCAL.read_text())["checkers"]
gcp = json.loads(GCP.read_text())["checkers"] if GCP.exists() else local


def common_tests(data):
    return [t for t in data["aitp"]["tests"] if all(t in data[c]["tests"] for c in data)]


local_common = common_tests(local)
local_large = [t for t in local["aitp"]["large"] if t in local_common]
small = [t for t in local_common if t not in local_large]
competitors_local = sorted(set(local) - {"aitp", "aitp4"})
competitors_gcp = sorted(set(gcp) - {"aitp", "aitp4"})
# A large test needs at least one competitor that measured it; mathlib in the
# old local data is AITP-only and stays out.
large = [t for t in gcp["aitp"]["large"]
         if t in gcp["aitp"]["tests"]
         and any(t in gcp[c]["tests"] for c in competitors_gcp)]


def ratio(value, best):
    mark = "✅" if value < best else "❌" if value > best else "＝"
    return f"{mark} {value / best:.3f}×"


def stats(names, data, competitors):
    """AITP's and the best competitors' wall total and peak RSS over `names`."""
    results = {}
    for checker in ["aitp", *competitors]:
        if not all(name in data[checker]["tests"] for name in names):
            continue
        rows = [data[checker]["tests"][name] for name in names]
        if all(r["correctness"] == "correct" for r in rows):
            results[checker] = (sum(r["wall_s"] for r in rows),
                                max(r["rss_bytes"] for r in rows))
    if "aitp" not in results or len(results) < 2:
        return None
    wall, rss = results.pop("aitp")
    fastest, speed = min((v[0], k) for k, v in results.items())
    lowest, memory = min((v[1], k) for k, v in results.items())
    return wall, rss, fastest, speed, lowest, memory


def badness(names, data, competitors):
    """Sort key putting AITP's worst time ratio, then worst RSS ratio, first."""
    s = stats(names, data, competitors)
    if s is None:
        return (0, 0)
    wall, rss, fastest, _, lowest, _ = s
    return (-wall / fastest, -rss / lowest)


def row(label, names, data, competitors):
    s = stats(names, data, competitors)
    if s is None:
        print(f"| {label} | — | — | — | — | — | — |")
        return
    wall, rss, fastest, speed, lowest, memory = s
    scale, unit = (1000, "ms") if wall < 1 else (1, "s")
    print(f"| {label} | {wall*scale:.3f} {unit} | {fastest*scale:.3f} {unit} ({speed}) "
          f"| {ratio(wall, fastest)} | {rss/2**20:.3f} MiB "
          f"| {lowest/2**20:.3f} MiB ({memory}) | {ratio(rss, lowest)} |")


def header():
    print("| 分野/name | AITP time | min time | AITP比 | AITP RSS | min RSS | AITP比 |")
    print("| :--- | ---: | ---: | ---: | ---: | ---: | ---: |")


if GCP.exists():
    source = (f"小規模テスト（{len(small)}件）は 2026-12-16 のローカル交互計測"
              "（AITP rev `73b3b13`）、"
              f"大規模テスト（{len(large)}件）は 2026-12-16 の GCP 交互計測"
              "（AITP rev `e5abc4d`、arena `b990dc5`）を使用。"
              "どちらも `scripts/arena-interleaved.py` で、各テストの全チェッカーを続けて実行した。"
              "小規模は計測中に同一機上の他プロセスで load average が約 30（終盤は 8 前後）あり、"
              "絶対値は上振れを含むが、各テストは全チェッカーが同じ条件で測られている。"
              "大規模は専用の Compute Engine c4-standard-8（8 vCPU）で測り、"
              "計測開始時の load average は約 3.5 だった。"
              "con-leche と con-ron は cedar を判定保留したため、"
              "大規模の競合最小値は残りの外部チェッカーから選んだ。")
else:
    source = ("2026-12-16 に同一機で、全チェッカーをテストごとに交互に実行した計測"
              "（`scripts/arena-interleaved.py`、計測自体は lka.py の `run_checker_on_test`）"
              "を使用。AITP は rev `73b3b13`。"
              "計測中は同一機上の他プロセスで load average が約 30（終盤は 8 前後）あり、"
              "絶対値は上振れを含むが、各テストは全チェッカーが続けて測られるので同じ条件で比較できる。")

print(f"""# Arena の時間と最大 RSS

{source}lean4lean / official / official-nightly は遅く、どの行でも最小にならないため、小規模のテスト一覧の先頭 65 件（bugs・corner-cases・cedar・init・init-prelude・other と perf の先頭 10 件）のみ交互計測に含め、残りは 2026-12-14 の値のまま。大規模は {len(large)} 件すべてを測った。AITP比は **AITP ÷ 他チェッカーの最小値**。分野別・ケース別の行は、時間の AITP比が悪い順（同じなら RSS の AITP比が悪い順）に並べた。✅ は AITP の方が小さく、❌ は大きい。＝ は同値。判定には丸め前の値を使う。

各行の全ケースに正解した外部チェッカーから、時間と RSS の最小値を別々に選んだ。AITP の4スレッド版は比較対象外。分野別の時間は経過時間の合計、RSS はピークの最大値。各ケースの計測は1回。

[生データ](raw/arena-local-latest.json)（小規模）と [GCP の生データ](raw/arena-gcp-large.json)（大規模）から `python3 scripts/arena-table.py` で標準出力に再生成できる。

## 集計と大規模ケース
""")
header()
row(f"小規模（{len(small)}件、ローカル）", small, local, competitors_local)
row(f"大規模（{len(large)}件、GCP）", large, gcp, competitors_gcp)
groups = sorted({t.split("/")[0] for t in small},
                key=lambda g: badness([t for t in small if t.split("/")[0] == g], local, competitors_local))
for group in groups:
    names = [t for t in small if t.split("/")[0] == group]
    row(f"{group}（{len(names)}件）", names, local, competitors_local)
for name in sorted(large, key=lambda t: badness([t], gcp, competitors_gcp)):
    row(name, [name], gcp, competitors_gcp)
for group in groups:
    print(f"\n## {group}\n")
    header()
    for name in sorted((t for t in small if t.split("/")[0] == group),
                       key=lambda t: badness([t], local, competitors_local)):
        row(name, [name], local, competitors_local)
