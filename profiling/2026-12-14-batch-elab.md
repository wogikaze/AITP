# バッチ elaborator（import-once）と async の問題（2026-12-14）

`scripts/batch-elab` は、lake が1ファイル1プロセスで行う elaboration を1プロセスにバッチする道具である。ベースモジュール（Mathlib）を一度だけ import し、各ファイルをコマンドループで逐次 elaborate して環境をスレッドし、新規定数を環境差分で集め、olean を経ずに直接 NDJSON へ書き出す。並列版は `scripts/batch-elab.py --shards K`（シャードごとにプロセスを分け、`scripts/merge-ndjson` で dedup＋トポソートしてマージする）。

## 結論

1. **同期版バッチは正しく、フルスライスで検証した。** 107ファイル・23,530新規定数、AITP が全件受理（52,585宣言、susz で4.48秒）。
2. **ただし壁時間では lake に勝てない。** スライスの DAG は深さ77のほぼチェーンで、臨界パスが律速である。lake（ファイル単位 async＋分岐並列）の約18分に対し、同期バッチ逐次は約36分、シャード版は約45分だった（依存の重複 elaborate のため）。
3. **async は2通り試したが、いずれも aux 宣言の取りこぼしで不正な export になる。** (a) 手動ループ＋async＋コマンド毎タスクドレイン: タスク内生成の aux 宣言（match splitter、方程式レンマ等）が主環境にマージされず、export が未宣言定数を参照して susz rule-p 違反で拒否された。(b) `Elab.Frontend.IO.processCommands` に preset した command state を渡す方式: 同じく splitter が後続コマンドから見えず kernel unknown constant になった。lake の runFrontend はヘッダスナップショット経由で正しくチェーンするためこの問題が起きないが、preset 利用ではチェーンが壊れる。
4. **バッチの利点は壁時間ではなく総CPUとメモリ、再現性である。** 107回の Mathlib import（1回約7秒・sys 中心）を1回に集約し、12プロセスの同時常駐（各7GB級）を1プロセスに置き換え、olean の書き読みと別プロセスでの export import（15.6秒）を省く。

## 計測（スライス107ファイル、VertexLabel 閉包）

| 方式 | 壁時間 | CPU (user+sys) | 最大RSS | 結果 |
| --- | ---: | ---: | ---: | --- |
| lake build（async、並列） | 約18分 | — | 12プロセス | olean 生成（9030 jobs、Mathlib はキャッシュ） |
| バッチ同期・逐次 | 2169秒 | 2110秒 | 12.6 GB | ✅ AITP受理 52,585宣言（susz 4.48秒） |
| バッチ手動async＋ドレイン | 1259秒 | 2566秒 | 12.8 GB | ❌ susz rule-p 違反（aux 取りこぼし） |
| バッチ同期シャード（4分割/同時3） | 2708秒 | 5333秒 | — | ✅ マージ後 AITP受理 52,590宣言 |

補足:

- 同期逐次の内訳は elaboration 合計2089秒（import 33秒含む）＋ export ダンプ。1ファイルあたり同期 elaboration は lake の async ジョブ時間より2〜5倍遅いファイルがある（例: StackFinite は同期42秒 vs lake 8.9秒）。async のファイル内並列化が効いているためで、これを失うのが同期バッチの最大の代償である。
- async 版の総 CPU（2566秒）は同期版（2110秒）より多く、壁時間だけが短い。取りこぼした aux 宣言は 宣言数差（53,319宣言中、参照先不明で rule-p 違反）として現れた。
- シャード版が遅い理由: topo 順の連続チャンクでは末尾シャードの閉包が全107ファイルになり（依存の重複 elaborate が合計238ファイル分）、深さ77の臨界パスも短縮されない。シャードは幅広い DAG 向けであり、このスライスには向かない。

## 使い方

```sh
# 逐次（既定、同期 elaboration、import は1回）:
python3 scripts/batch-elab.py --root <lean-dir> \
  --module OAI.Computability.DirectedFeedback.Machines.VertexLabel \
  --export out.ndjson
# シャード（幅広い DAG 向け）:
python3 scripts/batch-elab.py --root <lean-dir> --module <Top> \
  --shards 4 --jobs 3 --export out.ndjson
```

`--set Elab.async=false` は既定で強制される（前述の理由）。async を試す場合は明示的に上書きすること（export が不正になる可能性がある）。

## 残課題

- async で正しくチェーンするバッチ化（ヘッダスナップショット再利用 `--incr-header-save/load` の流用、またはスナップショット基盤への preset 方法の修正）。これが決まれば逐次でも約21分（async 実測値）から臨界パス並列で lake を上回れる見込み。
- シャード分割の改善（閉包重複を抑える DAG 分割。現行は連続チャンク）。
- バッチ同期の宣言集合は lake とバイト一致しない（simp 生成 aux の数え上げ差等、52,585 vs 51,788宣言）。kernel 検査は全件通るが、digest 一致を要求する用途には使えない。
