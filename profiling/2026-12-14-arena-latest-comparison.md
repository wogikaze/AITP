# kernel arena 最新版 vs AITP 比較と目標（2026-12-14）

結論を先に書く。arena 公式の方法（`lka.py run`）で最新 checker 群と同一条件・同一機械で測った結果、AITP は**安定性と総 wall time では最良**だが、**命令列（instructions）と大規模ケース個別の wall/RSS では nano-lean / slean / gruszka に負けている**分野がある。本書はその全分野の勝敗と、数値目標を保存する。

## 計測方法（arena と同じ方法）

- ランナー: lean-kernel-arena `origin/master` `96f60f6` の `lka.py run`（`uv run lka.py`）。checker ごとの `run:` コマンドをシェル実行し、`perf stat`（instructions / task-clock→CPU / duration→wall）+ GNU `time`（max RSS）を計測、timeout はテスト側 yaml の値（無ければ無制限）。これはサイト [arena.lean-lang.org](https://arena.lean-lang.org/) の公式結果と同じ形式（`results.json`）を出す方式である。
- checker は arena 定義どおり**ピンの rev からビルド**した（下表）。AITP は新規に `aitp.yaml`（および 4 スレッド版 `aitp4.yaml`）を追加して同じランナーで実行した（複製は `profiling/aitp-arena-checkers/`）。
- テスト: 配布 tarball の good 140 + bad 98（全ファイルの sha256 がサイト `results.json` のテスト定義と一致を確認）+ 既存 `_build` の init / std / reachability / init-prelude + `lka.py build-test cedar` で生成した cedar = **242 テスト**。mathlib は生成途中で打ち切ったためサイト公式値のみ（後述）。
- 機械: AMD Ryzen 5 5500（6C/12T）、RAM 23 GiB、WSL2。各 checker 1 回ずつ（順次実行、他負荷なし）。
- 生データ: `profiling/raw/arena-local-latest.json`（本機 lka 集計）、`profiling/raw/arena-site-latest.json`（サイト公式 42 checker 集計）、`scripts/parse-arena-results.py` で再集計可能。補助として同一機械のカスタム計測 `profiling/raw/latest-compare-custom-local.tsv`（arena 方式ではないため参考扱い）。

ローカル都合による逸脱と注意:

- slean は arena の PGO 手順をそのまま nightly rustc で実行した（stable では `if let` guards でコンパイル不可のため）。バイナリは同手順の成果物。
- gruszka は初回ビルドで PGO 用 `llvm-profdata` が無くバイナリが生成されなかった（lka のビルド文字列は末尾の `rm` で成功扱いになる）。stable に `llvm-tools` を入れて arena 手順で再ビルドし、再計測した。
- cedar 生成のためローカルの `lka.py` に 1 行パッチ（shell 実行を `/bin/bash` に固定。dash に `shopt` が無いため。242 テスト本計測はパッチ前に実施）。
- テストファイル配置: tarball の ndjson を `_build/tests` 形式に置き、stats の `timeout` 等はリポジトリのテスト yaml から補った。
- 1 回計測のため init-prelude のような 100 ms 未満の wall にはノイズが含まれる。

## 結果1: 本機 arena 方式（242 テスト合計）

| checker | 正解 | ⏱ wall合計 | 小計* | perf計* | CPU合計 | 命令列 | 最大🧠 |
| --- | --- | --- | --- | --- | --- | --- | --- |
| **AITP** | **242** | **23.69 s** | **7.97 s** | **5.22 s** | 119.4 s | 341.8 B | 635 MiB |
| AITP(4thr) | 242 | 29.31 s | 9.59 s | 6.58 s | 78.5 s | 340.2 B | 590 MiB |
| gruszka 0.3.5 | 242 | 43.31 s | 30.64 s | 24.53 s | **76.3 s** | 252.8 B | 1049 MiB |
| slean | 242 | 65.42 s | 47.79 s | 43.62 s | 149.7 s | 224.6 B | 3191 MiB |
| nano-lean | 242 | 73.32 s | 48.95 s | 46.32 s | 144.7 s | **202.8 B** | 3298 MiB |
| nanoda | 238 (+4 decline) | 364.1 s | 264.9 s | 262.7 s | 692.2 s | 2312 B | 4152 MiB |
| con-ron | 233 (+8 decline) | 331.8 s | 274.8 s | 265.1 s | 559.4 s | 1643 B | 3336 MiB |
| con-leche | 233 (+8 decline) | 302.4 s | 247.3 s | 243.8 s | 602.5 s | 2137 B | 5727 MiB |
| lean4lean | 236 (誤拒否6) | 840.9 s | 343.6 s | 332.8 s | 836.2 s | 4028 B | 7954 MiB |
| official-nightly | 242 | 734.0 s | 382.0 s | 370.2 s | 727.6 s | 2788 B | 7996 MiB |
| official v4.35.0 | 242 | 787.2 s | 395.9 s | 385.1 s | 781.5 s | 3474 B | 7978 MiB |

\* 小計 = 大規模5件（init-prelude/reachability/init/std/cedar）を除く237件、perf計 = `perf/*` 44件。

AITP は正解数で最多タイ（242）、合計・小計・perf の wall で最速。ただし CPU 合計と命令列では最良でない（後述）。

## 結果2: 大規模テスト個別（wall / 最大RSS / 命令列）

| テスト | AITP | 最速/最少の競合 | 判定 |
| --- | --- | --- | --- |
| init-prelude (1,840宣言) | 0.06 s / 12 MiB / 0.30 B | slean 0.04 s / nanoda 8 MiB / nano-lean 0.14 B | **負け**（wall・RSS・命令列） |
| reachability (4,413) | 4.62 s / 394 MiB / 58.8 B | gruszka 1.91 s / aitp4 302 MiB / slean 8.7 B | **負け**（全項目。命令列は6.8倍） |
| init (58,547) | 2.35 s / 217 MiB / 48.1 B | gruszka 1.79 s / aitp4 174 MiB / nano-lean 19.5 B | **負け**（wall・命令列） |
| std (101,146) | 4.93 s / 351 MiB / 79.9 B | gruszka 3.08 s / aitp4 324 MiB / nano-lean 32.4 B | **負け**（wall・命令列） |
| cedar (146,058) | **3.75 s** / 635 MiB / 117.0 B | AITP / gruszka 450 MiB / nano-lean 50.0 B | wall勝ち、RSS・命令列は**負け** |

既定（自動スレッド）の AITP は 4 スレッド版より RSS が大きく CPU も多い。wall では自動が cedar で効く一方、init では 4thr 版が RSS・CPU で勝つ。

## 結果3: 公式サイト最新結果（arena CI、42 checker、278 テスト）

AITP は未登録のためサイト順位には入っていない。最新ラウンド（2026-12-13/14）の上位は次のとおり（`results.json` から再集計、合計は大規模含む全278件）。

| checker | 正解（bad/good/perf/large） | ⏱合計 | 命令列 | 最大🧠 |
| --- | --- | --- | --- | --- |
| gruszka 0.3.5 | 90/104/46/8（全て） | 58.0 s | 970.7 B | 1.84 GiB |
| slean | 全て正解 | 72.2 s | 965.7 B | 4.62 GiB |
| nano-lean | 全て正解 | 77.8 s | **764.6 B** | 5.17 GiB |
| pestka 0.3.3 | 全て正解 | 194.1 s | 3039 B | 3.39 GiB |
| rpylean | 全て正解 | 196.9 s | 1139 B | 8.53 GiB |
| lean-jl | 全て正解 | 275.2 s | 996 B | 11.4 GiB |
| alien | 全て正解 | 452.0 s | 1702 B | 14.5 GiB |
| con-ron | 87/90 bad, 99/134 good, large 7/8 | 415.7 s | 7680 B | 4.14 GiB |
| nanoda | 87/90, 103/134相当（decline含む） | — | — | 5.9 GiB（サイト表示） |
| official-nightly | 全て正解 | — | — | 9.9 GiB（同） |

大規模個別（サイト、wall / RSS / 命令列の上位）: mathlib は gruszka 20.3 s / 1.84 GiB / 425 B、rpylean 20.9 s、slean 28.1 s、nano-lean 31.7 s / 315.8 B（命令列最少）、official 3029 s。cedar は rpylean 2.2 s、gruszka 2.6 s、slean 2.9 s、official 97.4 s。init は gruszka/rpylean 0.8 s、std は gruszka 1.5 s。機械が異なるため本機値と直接は比べられないが、「命令列の少ない NbE 系（slean/nano-lean/gruszka）が大規模で強い」構図は本機でも一致した。

本機でビルドできなかった checker（サイトのみ）: lean-jl（julia 未導入）、alien / kefir（nix 未導入）、pestka、rpylean、tenet 等。いずれもサイト表示では小規模スイート ⏱ 48〜70 s 台の最速群であり、wall では AITP の本機小計 7.97 s が別機械ながら大きく上回る。RSS では alien 14.5 GiB / lean-jl 11.4 GiB と大きい。

## 分野ごとの現状（負けている分野が目標）

[分野別・全242ケースの時間と最大 RSS の比較表](arena-table.md) で、各指標の最良の競合と AITP の勝敗を確認できます。

| 分野 | 現状（AITP） | 最良の競合（本機） | 差 |
| --- | --- | --- | --- |
| 正確性 bad拒否 | 98/98、誤受理0 | 同点（100%勢） | タイ |
| 正確性 good+large受理 | 144/144 | 同点 | タイ |
| 合計wall（242件） | 23.69 s | **AITP最速**（次点 gruszka 43.31 s） | 勝ち |
| 小規模wall（237件） | 7.97 s | **AITP最速** | 勝ち |
| perf wall（44件） | 5.22 s | **AITP最速** | 勝ち |
| 合計CPU | 119.4 s | gruszka 76.3 s | **負け** |
| 合計命令列 | 341.8 B | nano-lean 202.8 B | **負け** |
| 最大RSS（242件） | 635 MiB | aitp4 590 MiB / gruszka 1049 MiB | 実質AITP系最良、cedarで悪化 |
| init-prelude wall/RSS/命令列 | 0.06 s / 12 MiB / 0.30 B | slean 0.04 s / nanoda 8 MiB / nano 0.14 B | **負け** |
| reachability wall/RSS/命令列 | 4.62 s / 394 MiB / 58.8 B | gruszka 1.91 s / aitp4 302 MiB / slean 8.7 B | **負け** |
| init wall/命令列 | 2.35 s / 48.1 B | gruszka 1.79 s / nano 19.5 B | **負け** |
| std wall/命令列 | 4.93 s / 79.9 B | gruszka 3.08 s / nano 32.4 B | **負け** |
| cedar RSS/命令列 | 635 MiB / 117.0 B | gruszka 450 MiB / nano 50.0 B | **負け** |
| mathlib（サイト） | 未計測（本機生成中断） | gruszka 20.3 s / 1.84 GiB / nano 315.8 B | 未計測 |

## 目標（全分野で最良競合を上回る）

計測は本書の方法（lka.py、本機）で再現する。mathlib は本機生成後に同一基準で数値を確定する（当面はサイト値）。

| 分野 | 目標値 | 現在値 |
| --- | --- | --- |
| 正確性 | 242/242維持、誤受理0、decline/error 0 | 242/242 |
| 合計wall（242件） | ≤ 19.0 s | 23.69 s |
| 小規模wall（237件） | ≤ 6.5 s | 7.97 s |
| perf wall（44件） | ≤ 4.5 s | 5.22 s |
| init wall | ≤ 1.5 s | 2.35 s |
| std wall | ≤ 2.5 s | 4.93 s |
| reachability wall | ≤ 1.6 s | 4.62 s |
| cedar wall | ≤ 3.0 s（最良維持） | 3.75 s |
| init-prelude wall | ≤ 0.035 s | 0.06 s |
| 合計CPU | ≤ 70 s（自動・4thr両方） | 119.4 s / 78.5 s |
| 合計命令列 | ≤ 190 B | 341.8 B |
| init命令列 | ≤ 18 B | 48.1 B |
| std命令列 | ≤ 30 B | 79.9 B |
| reachability命令列 | ≤ 8.0 B | 58.8 B |
| cedar命令列 | ≤ 45 B | 117.0 B |
| init-prelude命令列 | ≤ 0.12 B | 0.30 B |
| mathlib命令列（サイト基準） | ≤ 300 B | 未計測 |
| 最大RSS（242件） | ≤ 550 MiB | 635 MiB |
| init RSS | ≤ 160 MiB | 217 MiB |
| std RSS | ≤ 300 MiB | 351 MiB |
| reachability RSS | ≤ 280 MiB | 394 MiB |
| cedar RSS | ≤ 420 MiB | 635 MiB |
| init-prelude RSS | ≤ 7 MiB | 12 MiB |
| mathlib RSS（サイト基準） | ≤ 1.3 GiB | 未計測 |
| mathlib wall（サイト基準） | ≤ 19 s 換算 | 未計測 |

優先順位の目安: reachability と cedar の命令列（6.8倍・2.3倍の差）が最大の伸びしろ。init/std の wall は gruszka の susz 経路に負けているため、ロード経路と命令列の削減が共通の打ち手になる。

## 再現手順

```sh
# arena 最新版（テストは不変、checker定義が最新）
git -C ../lean-kernel-arena pull --ff-only origin master   # 96f60f6
cp profiling/aitp-arena-checkers/*.yaml ../lean-kernel-arena/checkers/
(cd ../lean-kernel-arena && uv run lka.py build-checker aitp && uv run lka.py build-checker aitp4)
(cd ../lean-kernel-arena && uv run lka.py run --checker aitp)
python3 scripts/parse-arena-results.py
```

全 checker のビルドには slean（nightly rustc での PGO）と gruszka（stable の `llvm-tools` コンポーネントが必要）に注意（上記「逸脱」参照）。
