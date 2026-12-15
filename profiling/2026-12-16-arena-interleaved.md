# Arena 比較の交互計測による作り直し（2026-12-16）

結論を先に書く。[比較表](arena-table.md)で tutorial が「nano-lean の 1.64 倍遅い」となっていたのは、計測条件の違いによるものだった。AITP は 2026-12-15 に高負荷下で、外部チェッカーは 2026-12-14 に負荷の小さい状態で測っていた。全チェッカーをテストごとに交互に実行して測り直すと、tutorial は **nano-lean の 0.753 倍**、bugs は **nanoda の 0.888 倍**で、AITP の方が速い。

## なぜ小さいテストが条件の影響を受けるか

tutorial の入力は数百バイトで、AITP 単体では 1 件あたり CPU 1.4 ms、命令数は約 42 万しかない。arena で測る 1 件 10〜50 ms のほとんどは、プロセスの起動と OS のスケジューリングを待つ時間である。そのため検査の速さではなく、計測時のマシンの混み具合で値が決まる。

同じ時間帯に tutorial 141 件を交互に 2 周した予備計測（load average 約 29）でも、1 周の合計は AITP 1.53 s、nano-lean 2.14 s、nanoda 2.29 s で、AITP が最速だった。

## 計測方法

- `scripts/arena-interleaved.py` を使った。lka.py の `run_checker_on_test`（perf stat と GNU time、テストの timeout）をそのまま使い、テストを外側のループにして、各テストで全チェッカーを続けて実行する。`lka.py run` はチェッカーを外側に回すので、チェッカーごとに計測の時刻がずれる。
- AITP / aitp4 は rev `73b3b13` を arena の手順でビルドした（PGO プロファイル込み）。外部チェッカーは 2026-12-14 と同じビルドを使った。
- 対象は mathlib を除く 242 テスト。lean4lean / official / official-nightly は 1 チェッカーあたり 700 秒以上かかり、どの行でも最小にならない。そこでこの 3 つはテスト一覧の先頭 65 件（bugs・corner-cases・cedar・init・init-prelude・other と perf の先頭 10 件）だけを交互計測し、残りは 2026-12-14 の値のままにした。
- 計測中は同一機上の他プロセスで load average が約 30 あった（終盤は 8 前後）。絶対値は上振れを含むが、各テストは全チェッカーで続けて測るので比較の条件はそろっている。各ケースの計測は 1 回で、数十 ms のケースは 1 件単位ではノイズが大きい。分野の合計で比べること。
- aitp / aitp4 の mathlib の値は 2026-12-15（rev `3dd5bdc`）のまま。全チェッカー共通のテストではないので、比較表の集計には含まれない。

## 結果（分野別、AITP ÷ 他チェッカーの最小値）

| 分野 | 時間 | RSS |
| :--- | ---: | ---: |
| 全体（242件） | ✅ 0.303×（gruszka） | ✅ 0.433×（gruszka） |
| bugs（41件） | ✅ 0.888×（nanoda） | ❌ 1.346×（nanoda） |
| corner-cases（1件） | ❌ 1.097×（nanoda） | ❌ 1.129×（nanoda） |
| other（10件） | ✅ 0.737×（nano-lean） | ✅ 0.190×（slean） |
| perf（44件） | ✅ 0.178×（gruszka） | ✅ 0.092×（gruszka） |
| tutorial（141件） | ✅ 0.753×（nano-lean） | ✅ 0.209×（slean） |
| init-prelude | ❌ 1.042×（nano-lean） | ❌ 1.402×（nanoda） |
| init | ✅ 0.598×（gruszka） | ✅ 0.742×（gruszka） |
| reachability | ✅ 0.602×（nano-lean） | ✅ 0.219×（slean） |
| std | ✅ 0.573×（gruszka） | ✅ 0.787×（gruszka） |
| cedar | ✅ 0.658×（gruszka） | ✅ 0.817×（gruszka） |

時間で残る負けは corner-cases（1 件）と init-prelude で、どちらも差は 10% 未満である。RSS で残る負けは小さい入力での固定分で、ピークは bugs 5.9 MiB（nanoda 4.4 MiB）、corner-cases 3.0 MiB（2.7 MiB）、init-prelude 11.3 MiB（8.0 MiB）である。

## 再現

```sh
cd ../lean-kernel-arena
uv run ../AITP/scripts/arena-interleaved.py --exclude mathlib
cd ../AITP
python3 scripts/parse-arena-results.py
python3 scripts/arena-table.py > profiling/arena-table.md
```
