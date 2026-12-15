# kernel arena 最新版 vs AITP 比較と目標（2026-12-15 更新）

結論を先に書く。12-14 計測から 44 コミット進んだ最新ビルド（rev `3dd5bdc`、PGO プロファイル込み）で AITP を再計測した結果、242 テスト（+ 本機初計測の mathlib で 243 テスト）すべてに正解し、**合計命令列は 341.8 B → 144.5 B と大幅に減って目標（≤ 190 B）を達成、全チェッカー中最小**になった。reachability は wall・RSS・命令列すべての分野で目標を達成し、最大 RSS も 635 MiB → 534 MiB で目標（≤ 550 MiB）を達成した。一方、**今回の AITP 再計測は同一機上の他プロセスが約 7 コアを使用する高負荷（load average 13 前後）で行ったため、wall と CPU は上振れを含む**。空いた状態での再計測で wall/CPU の目標判定を確定する必要がある。残る主な差は init / std / cedar / init-prelude の命令列と RSS、init / cedar の wall、および mathlib（34.9 s / 2.64 GiB / 606.9 B）である。

## 計測方法（arena と同じ方法）

- ランナー: lean-kernel-arena `origin/master` `96f60f6` の `lka.py run`（`uv run lka.py`）。checker ごとの `run:` コマンドをシェル実行し、`perf stat`（instructions / task-clock→CPU / duration→wall）+ GNU `time`（max RSS）を計測、timeout はテスト側 yaml の値（無ければ無制限）。これはサイト [arena.lean-lang.org](https://arena.lean-lang.org/) の公式結果と同じ形式（`results.json`）を出す方式である。
- checker は arena 定義どおり**ピンの rev からビルド**した（下表）。AITP は `aitp.yaml`（既定スレッド）と `aitp4.yaml`（4 スレッド固定）を同じランナーで実行した（複製は `profiling/aitp-arena-checkers/`）。12-15 の再計測では AITP/aitp4 を rev `3dd5bdc` の musl バイナリ（PGO＋native CPU ビルド）で実行し、外部チェッカーの数値は 12-14 の同一機計測のままである。
- テスト: 配布 tarball の good 140 + bad 98（全ファイルの sha256 がサイト `results.json` のテスト定義と一致を確認）+ 既存 `_build` の init / std / reachability / init-prelude + `lka.py build-test cedar` で生成した cedar = **242 テスト**。12-15 の再計測時は `_build/tests/mathlib.ndjson`（5.9 GB、721,845 宣言）も生成済みだったため AITP/aitp4 は mathlib を含む **243 テスト**を実行し、比較表の合計は全 checker 共通の 242 テストで集計した（mathlib は別枠で表記）。
- 機械: AMD Ryzen 5 5500（6C/12T）、RAM 23 GiB、WSL2。各 checker 1 回ずつ（順次実行）。12-14 計測時は他負荷なし。**12-15 の AITP 再計測中は別プロセス（`train.py`）が約 680% CPU（約 7 コア）を使用し続けており、load average は 13 前後だった。** このため 12-15 の wall と CPU は上振れを含む（特に短時間ケース、cedar、wall が長い mathlib）。perf の命令列カウンタは比較的影響を受けにくい。
- 生データ: `profiling/raw/arena-local-latest.json`（本機 lka 集計。12-15 再計測分を反映し、コメントにあるとおり合計は全 checker 共通テストで集計）、`profiling/raw/arena-site-latest.json`（サイト公式 42 checker 集計）、`scripts/parse-arena-results.py` で再集計可能。補助として同一機械のカスタム計測 `profiling/raw/latest-compare-custom-local.tsv`（arena 方式ではないため参考扱い）。

ローカル都合による逸脱と注意:

- slean は arena の PGO 手順をそのまま nightly rustc で実行した（stable では `if let` guards でコンパイル不可のため）。バイナリは同手順の成果物。
- gruszka は初回ビルドで PGO 用 `llvm-profdata` が無くバイナリが生成されなかった（lka のビルド文字列は末尾の `rm` で成功扱いになる）。stable に `llvm-tools` を入れて arena 手順で再ビルドし、再計測した。
- cedar 生成のためローカルの `lka.py` に 1 行パッチ（shell 実行を `/bin/bash` に固定。dash に `shopt` が無いため。242 テスト本計測はパッチ前に実施）。
- テストファイル配置: tarball の ndjson を `_build/tests` 形式に置き、stats の `timeout` 等はリポジトリのテスト yaml から補った。
- 1 回計測のため init-prelude のような 100 ms 未満の wall にはノイズが含まれる。12-15 の AITP 再計測は上記の高負荷のため、12-14 の値との単純比較には注意が必要。

## 結果1: 本機 arena 方式（242 テスト合計、12-15 更新）

| checker | 正解 | ⏱ wall合計 | 小計* | perf計* | CPU合計 | 命令列 | 最大🧠 |
| --- | --- | --- | --- | --- | --- | --- | --- |
| **AITP** | **242**（mathlib込み243/243） | **19.98 s** | 10.18 s | 5.60 s | 81.1 s | 144.5 B | 534 MiB |
| AITP(4thr) | 242（mathlib込み243/243） | 26.26 s | **9.31 s** | **5.39 s** | **67.3 s** | **144.1 B** | **418 MiB** |
| gruszka 0.3.5 | 242 | 43.31 s | 30.64 s | 24.53 s | 76.3 s | 252.8 B | 1049 MiB |
| slean | 242 | 65.42 s | 47.79 s | 43.62 s | 149.7 s | 224.6 B | 3191 MiB |
| nano-lean | 242 | 73.32 s | 48.95 s | 46.32 s | 144.7 s | 202.8 B | 3298 MiB |
| nanoda | 238 (+4 decline) | 364.1 s | 264.9 s | 262.7 s | 692.2 s | 2312 B | 4152 MiB |
| con-ron | 233 (+8 decline) | 331.8 s | 274.8 s | 265.1 s | 559.4 s | 1643 B | 3336 MiB |
| con-leche | 233 (+8 decline) | 302.4 s | 247.3 s | 243.8 s | 602.5 s | 2137 B | 5727 MiB |
| lean4lean | 236 (誤拒否6) | 840.9 s | 343.6 s | 332.8 s | 836.2 s | 4028 B | 7954 MiB |
| official-nightly | 242 | 734.0 s | 382.0 s | 370.2 s | 727.6 s | 2788 B | 7996 MiB |
| official v4.35.0 | 242 | 787.2 s | 395.9 s | 385.1 s | 781.5 s | 3474 B | 7978 MiB |

\* 小計 = 大規模5件（init-prelude/reachability/init/std/cedar）を除く237件、perf計 = `perf/*` 44件。AITP/aitp4 の行は 12-15 再計測（高負荷込み）、外部チェッカーは 12-14 計測。mathlib は共通 242 テストの集計に含めず、AITP 34.91 s / 2701 MiB / 606.91 B、aitp4 98.43 s / 2600 MiB / 606.46 B（CPU はそれぞれ 317.9 s / 368.1 s）。

AITP は正解数で最多タイ（242、mathlib を含めると 243/243）、合計 wall で最速（小計・perf は aitp4 を含め AITP 系が最速。ただし 12-15 の wall は高負荷で上振れ）、CPU 合計は aitp4 が最良、命令列と最大 RSS は AITP 系が最良で目標を達成した。

## 結果2: 大規模テスト個別（wall / 最大RSS / 命令列、12-15 更新）

| テスト | AITP | 最速/最少の競合 | 判定 |
| --- | --- | --- | --- |
| init-prelude (1,840宣言) | 0.123 s / 11.5 MiB / 0.18 B | slean 0.038 s / nanoda 8.0 MiB / nano-lean 0.14 B | **負け**（wall・RSS・命令列） |
| reachability (4,413) | 0.744 s / 92.0 MiB / 5.71 B | gruszka 1.91 s / slean 387 MiB / slean 8.70 B | **勝ち**（外部競合全項目。aitp4 は 1.85 s / 44.4 MiB / 5.66 B） |
| init (58,547) | 1.85 s / 287 MiB / 21.9 B | gruszka 1.79 s / gruszka 230 MiB / nano-lean 19.5 B | wall・命令列は僅差負け（RSS は aitp4 199.6 MiB が最良） |
| std (101,146) | 2.28 s / 384 MiB / 37.4 B | gruszka 3.08 s / gruszka 339 MiB / nano-lean 32.4 B | wall勝ち、RSS・命令列は**負け**（RSS は aitp4 305.7 MiB） |
| cedar (146,058) | 4.81 s / 535 MiB / 55.3 B | gruszka 5.83 s / gruszka 450 MiB / nano-lean 50.0 B | wall勝ち、RSS・命令列は**負け**（RSS は aitp4 417.9 MiB） |
| mathlib (721,845宣言) | 34.91 s / 2.64 GiB / 606.9 B | 外部は本機未計測（参考: サイト gruszka 20.3 s / 1.84 GiB、nano-lean 315.8 B） | 参考値。目標未達（別機比較） |

結果2の AITP は 12-15 計測（高負荷込み）、外部チェッカーの最良値は 12-14 計測。mathlib は AITP 34.91 s / CPU 317.9 s / 2701 MiB、aitp4 98.43 s / CPU 368.1 s / 2600 MiB。

既定（自動スレッド）の AITP は 4 スレッド版より RSS が大きく CPU も多い。wall では自動が cedar をはじめ大規模ケースで効く一方、init-prelude は 4thr 版が速く、RSS・CPU は 4thr 版が全大規模で小さい。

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

本機でビルドできなかった checker（サイトのみ）: lean-jl（julia 未導入）、alien / kefir（nix 未導入）、pestka、rpylean、tenet 等。いずれもサイト表示では小規模スイート ⏱ 48〜70 s 台の最速群であり、wall では別機械ながら本機 AITP の合計 19.98 s（12-15、高負荷）が上回る。RSS では alien 14.5 GiB / lean-jl 11.4 GiB と大きい。

## 分野ごとの現状（負けている分野が目標、12-15 更新）

[分野別・全242ケースの時間と最大 RSS の比較表](arena-table.md) で、各指標の最良の競合と AITP の勝敗を確認できます。AITP 列は 12-15 再計測（高負荷込み）、外部チェッカー列は 12-14 計測です。

| 分野 | 現状（AITP） | 最良の競合（本機） | 差 |
| --- | --- | --- | --- |
| 正確性 bad拒否 | 98/98、誤受理0 | 同点（100%勢） | タイ |
| 正確性 good+large受理 | 242/242 + mathlib受理（243/243） | 同点 | タイ |
| 合計wall（242件） | 19.98 s | **AITP最速**（次点 gruszka 43.31 s） | 勝ち |
| 小規模wall（237件） | 10.18 s（aitp4 9.31 s） | **AITP系最速**（外部最小 gruszka 30.64 s） | 勝ち（目標未達） |
| perf wall（44件） | 5.60 s（aitp4 5.39 s） | **AITP系最速**（外部最小 gruszka 24.53 s） | 勝ち（目標未達） |
| 合計CPU | 81.1 s（aitp4 67.3 s） | gruszka 76.3 s | aitp4勝ち・自動は**負け** |
| 合計命令列 | 144.5 B（aitp4 144.1 B） | nano-lean 202.8 B | **勝ち**（目標≤190 B達成） |
| 最大RSS（242件） | 534 MiB（aitp4 418 MiB） | aitp4 418 MiB / gruszka 1049 MiB | **AITP系最良**（目標≤550 MiB達成） |
| init-prelude wall/RSS/命令列 | 0.123 s / 11.5 MiB / 0.18 B | slean 0.038 s / nanoda 8.0 MiB / nano 0.14 B | **負け** |
| reachability wall/RSS/命令列 | 0.744 s / 92.0 MiB / 5.71 B | gruszka 1.91 s / aitp4 44.4 MiB / slean 8.70 B | wall・命令列勝ち（RSSはaitp4最良） |
| init wall/命令列 | 1.85 s / 21.9 B | gruszka 1.79 s / nano 19.5 B | **負け**（僅差。RSSはaitp4 199.6 MiB最良） |
| std wall/命令列 | 2.28 s / 37.4 B | gruszka 3.08 s / nano 32.4 B | wall勝ち、命令列**負け**（RSSはaitp4 305.7 MiB最良） |
| cedar wall/RSS/命令列 | 4.81 s / 535 MiB / 55.3 B | gruszka 5.83 s / gruszka 450 MiB / nano 50.0 B | wall勝ち、RSS・命令列**負け**（RSSはaitp4 417.9 MiB最良） |
| mathlib（本機、12-15初計測） | 34.91 s / 2.64 GiB / 606.9 B | （サイト参考）gruszka 20.3 s / 1.84 GiB / nano 315.8 B | 参考値。全項目目標未達（別機比較） |

## 目標（全分野で最良競合を上回る）

計測は本書の方法（lka.py、本機）で再現する。現在値は 12-15 再計測（AITP 既定スレッド、高負荷込み）。mathlib は 12-15 に本機で初計測した（AITP/aitp4 のみ、競合はサイト値のみ）。wall/CPU の現在値は高負荷の影響を含むため、空いた状態での再計測で判定を確定する。

| 分野 | 目標値 | 現在値 |
| --- | --- | --- |
| 正確性 | 242/242維持、誤受理0、decline/error 0 | 242/242 + mathlib受理（243/243） |
| 合計wall（242件） | ≤ 19.0 s | 19.98 s |
| 小規模wall（237件） | ≤ 6.5 s | 10.18 s（aitp4 9.31 s） |
| perf wall（44件） | ≤ 4.5 s | 5.60 s（aitp4 5.39 s） |
| init wall | ≤ 1.5 s | 1.85 s |
| std wall | ≤ 2.5 s | 2.28 s |
| reachability wall | ≤ 1.6 s | 0.744 s |
| cedar wall | ≤ 3.0 s（最良維持） | 4.81 s |
| init-prelude wall | ≤ 0.035 s | 0.123 s |
| 合計CPU | ≤ 70 s（自動・4thr両方） | 81.1 s / 67.3 s |
| 合計命令列 | ≤ 190 B | 144.5 B |
| init命令列 | ≤ 18 B | 21.9 B |
| std命令列 | ≤ 30 B | 37.4 B |
| reachability命令列 | ≤ 8.0 B | 5.71 B |
| cedar命令列 | ≤ 45 B | 55.3 B |
| init-prelude命令列 | ≤ 0.12 B | 0.18 B |
| mathlib命令列（サイト基準） | ≤ 300 B | 606.9 B |
| 最大RSS（242件） | ≤ 550 MiB | 534 MiB（aitp4 418 MiB） |
| init RSS | ≤ 160 MiB | 287 MiB（aitp4 200 MiB） |
| std RSS | ≤ 300 MiB | 384 MiB（aitp4 306 MiB） |
| reachability RSS | ≤ 280 MiB | 92.0 MiB（aitp4 44.4 MiB） |
| cedar RSS | ≤ 420 MiB | 535 MiB（aitp4 418 MiB） |
| init-prelude RSS | ≤ 7 MiB | 11.5 MiB |
| mathlib RSS（サイト基準） | ≤ 1.3 GiB | 2.64 GiB（aitp4 2.54 GiB） |
| mathlib wall（サイト基準） | ≤ 19 s 換算 | 34.91 s（aitp4 98.43 s） |

優先順位の目安: 12-15 計測で合計命令列（144.5 B ≤ 190 B）と reachability の全項目、合計 RSS（534 MiB ≤ 550 MiB）は目標を達成した。ただし wall/CPU は他プロセスによる高負荷（load average 13 前後）の影響を含むため、まず空いた状態で再計測して wall/CPU の達成状況を確定する。残る主な差は init / std / cedar / init-prelude の命令列と RSS、init / cedar の wall、mathlib（606.9 B / 2.64 GiB / 34.91 s）の改善である。

## 再現手順

```sh
# arena 最新版（テストは不変、checker定義が最新）
git -C ../lean-kernel-arena pull --ff-only origin master   # 96f60f6
cp profiling/aitp-arena-checkers/*.yaml ../lean-kernel-arena/checkers/
(cd ../lean-kernel-arena && uv run lka.py build-checker 'aitp*')
(cd ../lean-kernel-arena && uv run lka.py run --checker 'aitp*')
python3 scripts/parse-arena-results.py
python3 scripts/arena-table.py > profiling/arena-table.md
```

`profiling/aitp-arena-checkers/*.yaml` の `rev` は最新の AITP コミットに更新してからビルドする。`_build/tests/mathlib.ndjson` がある環境では `lka.py run` が mathlib を含む 243 テストを実行し、`parse-arena-results.py` は全 checker 共通の 242 テストで合計を集計する。全 checker のビルドには slean（nightly rustc での PGO）と gruszka（stable の `llvm-tools` コンポーネントが必要）に注意（上記「逸脱」参照）。
