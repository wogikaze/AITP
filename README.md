# AITP

Rust で実装した Lean 4 の依存型カーネルの初版です。

```sh
cargo run -- declarations.ndjson
cargo run -- - < declarations.ndjson
```

入力は独自の NDJSON と lean4export 3.1/3.2 NDJSON に対応します。以下は独自形式です。空行を飛ばし、依存先が先に現れる順で宣言を検査します。診断は行番号つきで標準エラーに出力します。終了コードは受理が 0、拒否が 1、未対応機能や検査上限による判定保留が 2 です。公理は仮定として環境に登録されます。

```json
{"kind":"axiom","name":"P","ty":{"tag":"sort","level":"zero"}}
{"kind":"axiom","name":"p","ty":{"tag":"const","name":"P"}}
{"kind":"theorem","name":"example","ty":{"tag":"const","name":"P"},"value":{"tag":"const","name":"p"}}
```

宣言は `axiom`、`definition`、`theorem`、`opaque` に対応します。`params` は省略可能な宇宙パラメータ名の配列で、公理以外は `value` が必要です。変数は 0 始まりの de Bruijn index で表します。

| 式の `tag` | フィールド |
| --- | --- |
| `bvar` | `index` |
| `sort` | `level` |
| `const` | `name`、`levels`（省略可） |
| `app` | `fun`、`arg` |
| `lam`、`pi` | `domain`、`body` |
| `let` | `ty`、`value`、`body` |

宇宙レベルは `"zero"`、`{"succ":"zero"}`、`{"param":"u"}`、`{"max":[a,b]}`、`{"imax":[a,b]}` の形式です。`a` と `b` には宇宙レベルを入れます。

型検査は β・δ・ι・ζ 簡約、関数と構造体の η、証明無関係性、`imax` を含む宇宙比較に対応します。lean4export 入力では、帰納型から再帰子の型と簡約規則を再構成し、エクスポート内の宣言と照合します。添字付き帰納型、閉じた相互・入れ子の帰納型、射影、商型、自然数と文字列リテラルに対応しています。閉じた `Decidable.decide` の評価と、閉じたデータ値どうしの比較（一致・不一致の判定）には、置換を行わない call-by-need 評価器を使います。この評価器はカーネルの簡約規則だけを適用し、定理の証明も展開するので、整礎再帰による計算もたどれます。値の一致は、宇宙レベルが引数で決まる場合にしか結論しません。簡約が止まった場合は通常の簡約に戻ります。検査には宣言ごとの計算量と再帰深度の上限があります。環境変数 `AITP_SLOW` に秒数を指定すると、その時間以上かかった宣言の行番号と所要時間を標準エラーに出力します。計算量の上限は環境変数 `AITP_FUEL` で変更できます。

## 実行時診断

環境変数 `AITP_DIAG` で、実行中のカーネルの状態を観測できます。標準出力と終了コードは変わりません。人間向けの出力は標準エラーに、機械処理用の NDJSON は `AITP_DIAG_LOG`（既定は `aitp-diag-<pid>.ndjson`）に逐次書き込まれ、1 秒ごとに書き出すので強制終了後も残ります。

| レベル | 内容 |
| --- | --- |
| `off`（既定） | 診断なし |
| `basic` | 1 秒ごとの進捗（読み込み量・速度・宣言数・現在の宣言と行番号・経過時間・RSS・アリーナのノード数）、遅い宣言の報告 |
| `detailed` | 処理フェーズのスタック、性能カウンタ（簡約規則・キャッシュ・アリーナ）、サンプリングによるフェーズ別時間、1 秒以上終わらない宣言の停滞報告とカーネル側スナップショット（5 秒ごとに更新） |
| `trace` | `detailed` に加えて、フェーズ別の正確な inclusive/exclusive 時間、宣言ごとの開始・終了イベント、`AITP_DIAG_TRACE_MS`（既定 10）ミリ秒以上かかった呼び出しの記録（宣言ごとに最大 1 万件） |

`AITP_DIAG_SLOW`（秒、既定 1）以上かかった宣言は `slow_declaration` として、カウンタの差分とともに記録されます。実行中のプロセスに `SIGUSR1` を送ると、その時点の状態とスナップショットを出力します（`kill -USR1 <pid>`）。スナップショットには、処理中の式の種類・先頭の定数・大きさ・深さ、同じ式に対する処理の繰り返し回数、キャッシュの大きさが含まれます。NDJSON のイベント種別は `progress`、`declaration_start`、`declaration_end`、`slow_declaration`、`stall`、`snapshot`、`call`、`error`、`summary` です。`error` イベントには、拒否理由の意味カテゴリを表す安定したコード `error_kind`（`type_mismatch`、`universe_arity`、`duplicate_declaration`、`duplicate_universe_parameter`、`undeclared_universe_parameter`、`theorem_not_prop`、`non_positive` のいずれか。該当しない場合は `null`）が含まれます。分類できたエラーでは `kind` フィールドにも同じコードが入り、宣言の種類は `decl_kind` に残ります。

## Lean Kernel Arena

```sh
mkdir -p target/arena
curl -fsSL https://arena.lean-lang.org/lean-arena-tests.tar.gz -o target/arena/tests.tar.gz
tar -xzf target/arena/tests.tar.gz -C target/arena
cargo build --release
python3 scripts/run-arena.py target/arena
```

配布アーカイブには `mathlib` など 10 MB を超えるケースが含まれません。これらは [lean-kernel-arena](https://github.com/leanprover/lean-kernel-arena) のリポジトリで生成します。AITP と同じ階層に置くと、実行スクリプトが自動で検出します（場所は `--arena-repo` で指定できます）。

```sh
git clone --depth 1 https://github.com/leanprover/lean-kernel-arena ../lean-kernel-arena
(cd ../lean-kernel-arena && uv run lka.py build-test init std reachability)
python3 scripts/run-arena.py target/arena --only 'large/*'
```

リポジトリで宣言されていても未生成の大規模テストは ⬜ として表示します。`--skip 'large/mathlib*'` で個別に除外でき、`--no-large` を付けると大規模テストをすべて除外します。大規模テストの時間上限には、テスト宣言の `timeout` を使います。

結果は [arena.lean-lang.org](https://arena.lean-lang.org/) と同じ形式で表示されます。端末には、チェッカー行（✋ と 👍 それぞれの ✅ ❌ 🚫、合計時間 ⏱、最大メモリ 🧠）と、グループ別のテスト表（Expected、Result、⏱、🧠）が出ます。`perf/` と不一致のケースは個別に表示し、`--details` を付けるとすべてのケースを表示します。ケース別の判定、実行時間、最大メモリ使用量（最大 RSS）、診断は `target/arena/results.tsv` に保存され、同じ内容の HTML レポートが `target/arena/report.html` に出力されます。`--render-only` を付けると、テストを実行せずに既存の TSV から表示だけを作り直します。期待結果との不一致や判定保留がある場合、実行スクリプトは終了コード 1 を返します。

## テスト結果

Lean Kernel Arena での結果です（2026-12-11 時点）。✋ は拒否が期待されるケース、👍 は受理が期待されるケースです。

| 対象 | 件数 | 正解 | 誤判定 | 判定保留 |
| --- | --- | --- | --- | --- |
| 配布アーカイブ ✋（`bad/`） | 98 | 98 | 0 | 0 |
| 配布アーカイブ 👍（`good/`） | 140 | 140 | 0 | 0 |
| 大規模テスト 👍（`large/`、生成済みの 8 件） | 8 | 8 | 0 | 0 |

大規模テストの内訳は次のとおりです。⏱ は経過時間、🧠 は最大 RSS です。

| テスト | 結果 | ⏱ | 🧠 |
| --- | --- | --- | --- |
| init-prelude | 👍 | 145 ms | 16.3 MB |
| reachability | 👍 | 7.77 s | 52.9 MB |
| init | 👍 | 1.36 min | 532 MB |
| std | 👍 | 2.87 min | 1.6 GB |
| navier-stokes-euler | 👍 | 2.11 min | 4.1 GB |
| con-leche | 👍 | 10.6 min | 4.7 GB |
| cslib | 👍 | 11.8 min | 4.0 GB |
| mathlib | 👍 | 7.8 min | 8.2 GB |
| cedar | 未生成 | — | — |

mathlib と navier-stokes-euler は現在のコードで個別に実行した結果で、それ以外の大規模テストは 2026-12-10 の一括実行の結果です。

## 他カーネルとの速度比較

2026-12-11 に同一機械（Intel Core Ultra 7 155H、11 GiB RAM、WSL2）上で、AITP と Lean 4.35 ツールチェイン同梱の他カーネルバイナリを同一 NDJSON 入力で比較しました。計測は外部 wall-clock と最大 RSS で、小規模スイートは good/bad 全 238 件（1 回）、init-prelude と reachability は 3 回反復の中央値です。使用スレッドは AITP が既定（最大 12）、nanoda と con-leche / con-ron が 4、公式 leanchecker と lean4lean が 1 です。生データは `target/arena/bench-small.tsv`、`bench-med.tsv`、`bench-init.tsv` にあります。

配布アーカイブ全件の合計（タイムアウトした実行を除く）:

| カーネル | 正解（👍/✋） | 👍 合計 ⏱ | ✋ 合計 ⏱ | 👍 タイムアウト（>120 s） | 👍 最大 🧠 |
| --- | --- | --- | --- | --- | --- |
| AITP | 140/98 | 5.8 s | 13.1 s | 0 | 184 MB |
| 公式 leanchecker | 138/98 | 483 s | 214 s | 2 | 4.3 GB |
| nanoda | 129/92 | 325 s | 82 s | 2 | 4.4 GB |
| lean4lean | 134/97 | 351 s | 55 s | 1 | 4.2 GB |
| con-leche | 129/98 | 308 s | 131 s | 2 | 4.6 GB |
| con-ron | 129/98 | 337 s | 93 s | 2 | 5.8 GB |

`perf/` の 36 件では AITP の合計が 5.3 s であるのに対し、他カーネルは 306〜473 s（タイムアウト分を除く）でした。例えば `magma-list-deep-n36` は AITP が 0.37 s で完了する一方、他カーネルはすべて 120 s の上限に達し、`gf3-matrix-product` も AITP が 0.88 s に対し公式 8.0 s、nanoda 15.9 s、con-leche 31.9 s、con-ron は上限超過でした。通常の小ケースは起動時間律速で、AITP は nanoda と同程度（中央値 4 ms）です。

大規模テストの比較（⏱ は中央値〈init は 1 回〉、🧠 は最大 RSS）: 計測中は別作業の影響で機械に負荷がかかっており絶対値は無負荷時の 2〜4 倍に膨らんでいるため、比率として読んでください（無負荷時の予備計測では init-prelude が AITP 0.15 s、公式 0.58 s、nanoda 0.14 s でした）。

| テスト | AITP | 公式 | nanoda | lean4lean | con-leche | con-ron |
| --- | --- | --- | --- | --- | --- | --- |
| init-prelude | 0.54 s / 68 MB | 2.41 s / 106 MB | 0.49 s / 13 MB | 2.58 s / 31 MB | 1.93 s / 23 MB | 1.42 s / 57 MB |
| reachability | 24.5 s / 403 MB | 130.8 s / 1.7 GB | 28.7 s / 2.3 GB | 誤って拒否（1.5 s） | 65.5 s / 4.9 GB | 42.0 s / 2.6 GB |
| init | （下記参照） | 162 s / 604 MB | 34 s / 505 MB | 5 分超で打ち切り | 未計測 | 未計測 |

計測時点の作業ツリー版 AITP は `init.ndjson` を拒否してしまうため、init の AITP 値は入っていません（上表の過去結果は修正前のコードによるものです）。修正後に再計測して更新します。なお nanoda と lean4lean の判定の差には、ツールチェイン同梱バイナリの設定依存の可能性もあるため、各プロジェクトの最新ビルドでの再計測が必要です。
