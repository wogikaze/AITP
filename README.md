# AITP

Rust で実装した Lean 4 の依存型カーネルです。lean4export の NDJSON（および susz バイナリ形式）を入力として宣言を並列に型検査します。

ビルドは musl 静的リンクが既定です（`.cargo/config.toml` の `build.target`）。小規模入力時のメモリ使用量を抑えるためです。事前に `rustup target add x86_64-unknown-linux-musl` と、Cコンパイラとして `zig`（`scripts/musl-cc` が自動検出します）または musl-tools を用意してください。glibc版が欲しい場合は `--target x86_64-unknown-linux-gnu` を付けてください。

```sh
cargo run --release -- declarations.ndjson
cargo run --release -- - < declarations.ndjson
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

型検査は β・δ・ι・ζ 簡約、関数と構造体の η、証明無関係性、`imax` を含む宇宙比較に対応します。lean4export 入力では、帰納型から再帰子の型と簡約規則を再構成し、エクスポート内の宣言と照合します。添字付き帰納型、閉じた相互・入れ子の帰納型、射影、商型、自然数と文字列リテラルに対応しています。閉じた `Decidable.decide` の評価と、閉じたデータ値どうしの比較（一致・不一致の判定）には、置換を行わない call-by-need 評価器を使います。この評価器はカーネルの簡約規則だけを適用し、定理の証明も展開するので、整礎再帰による計算もたどれます。値の一致は、宇宙レベルが引数で決まる場合にしか結論しません。簡約が止まった場合は通常の簡約に戻ります。検査には宣言ごとの計算量と再帰深度の上限があります。

## 環境変数

| 変数 | 内容 |
| --- | --- |
| `AITP_THREADS` | 検査ワーカー数。未指定時は入力サイズで決まります（1 MiB未満は1、16 MiB未満は2、それ以上は利用可能コア数（最大24））。stdinなどサイズ不明の場合は全コアです |
| `AITP_FUEL` | 宣言ごとの計算量（fuel）上限 |
| `AITP_SLOW` | 秒数を指定すると、その時間以上かかった宣言の行番号と所要時間を標準エラーに出力します |
| `AITP_DIAG` | 実行時診断（下記） |
| `AITP_PROFILE` | SIGPROFサンプリングプロファイラの出力先。呼び出し元を記録するには `RUSTFLAGS="-C force-frame-pointers=yes"` でビルドしてください |
| `AITP_PROF` / `AITP_PROF_OUT` / `AITP_PROF_JSON` | フェーズ内訳の出力（`table`/`json`/`0`）。`AITP_PERFETTO_TRACE=<path>` で Perfetto/Chrome形式トレースも出力します |
| `AITP_UNINDEXED_ARENA` | ベースアリーナのハッシュコンシングを無効化するか（`1`=常時無効、`0`=常時有効、それ以外は大規模入力時に自動） |
| `AITP_FAST_SCAN` | 大規模NDJSONの並列直接ロードを無効化するには `0` |
| `AITP_FORCE_WORKERS` | 宣言数によらずワーカー数を使います（`1`） |
| `AITP_SESSION_NODES` | NbEセッションを維持するノード数の上限（既定32768、0でセッション無効） |
| `AITP_MMAP` | susz/NDJSONの大規模ファイルのmmapを無効化するには `0` |
| `AITP_SUSZ_EAGER_BLOCKS` | suszのproofブロックを遅延デコードせず常時先読みします（`1`） |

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

`cargo build --release` の成果物は musl バイナリ（`target/x86_64-unknown-linux-musl/release/aitp`）です。実行スクリプトはこのパスを自動で検出します。

配布アーカイブには `mathlib` など 10 MB を超えるケースが含まれません。これらは [lean-kernel-arena](https://github.com/leanprover/lean-kernel-arena) のリポジトリで生成します。AITP と同じ階層に置くと、実行スクリプトが自動で検出します（場所は `--arena-repo` で指定できます）。

```sh
git clone --depth 1 https://github.com/leanprover/lean-kernel-arena ../lean-kernel-arena
(cd ../lean-kernel-arena && uv run lka.py build-test init std reachability cedar)
python3 scripts/run-arena.py target/arena --only 'large/*'
```

リポジトリで宣言されていても未生成の大規模テストは ⬜ として表示します。`--skip 'large/mathlib*'` で個別に除外でき、`--no-large` を付けると大規模テストをすべて除外します。大規模テストの時間上限には、テスト宣言の `timeout` を使います。

結果は [arena.lean-lang.org](https://arena.lean-lang.org/) と同じ形式で表示されます。端末には、チェッカー行（✋ と 👍 それぞれの ✅ ❌ 🚫、合計時間 ⏱、最大メモリ 🧠）と、グループ別のテスト表（Expected、Result、⏱、🧠）が出ます。`perf/` と不一致のケースは個別に表示し、`--details` を付けるとすべてのケースを表示します。ケース別の判定、実行時間、最大メモリ使用量（最大 RSS）、診断は `target/arena/results.tsv` に保存され、同じ内容の HTML レポートが `target/arena/report.html` に出力されます。`--render-only` を付けると、テストを実行せずに既存の TSV から表示だけを作り直します。期待結果との不一致や判定保留がある場合、実行スクリプトは終了コード 1 を返します。

## テスト結果

Lean Kernel Arena での結果です（2026-12-13 計測、最新コード）。✋ は拒否が期待されるケース、👍 は受理が期待されるケースです。

| 対象 | 件数 | 正解 | 誤判定 | 判定保留 |
| --- | --- | --- | --- | --- |
| 配布アーカイブ ✋（`bad/`） | 98 | 98 | 0 | 0 |
| 配布アーカイブ 👍（`good/`） | 140 | 140 | 0 | 0 |
| 大規模テスト 👍（`large/`、生成済みの 9 件） | 9 | 9 | 0 | 0 |

配布アーカイブの小規模スイート（`good/` と `bad/` の238件）について、実行スクリプトの `--no-large` 実行（`bad/perf/ite-taken-branch-bad` を除く237件、診断オフ）では、受理は合計3.36秒、拒否は合計2.04秒（最大RSSのピークは163.6MB）でした。`ite-taken-branch-bad` はスクリプトの検証対象からは外していますが、個別実行では拒否できていることを確認しています（1.69秒、144MB）。ケース1件あたりの時間の中央値は約3msです。

大規模テストの内訳は次のとおりです。⏱ は経過時間、🧠 は最大 RSS です。計測は外部 wall-clock と最大 RSS で、同一機械（Intel Core Ultra 7 155H、22スレッド、約12 GiB RAM、WSL2）上で1回ずつ実行しました。並列ローダはスキャン済みのファイルページをその都度手放すため、ピークRSSはロード中のファイル常駐分を含みません（mathlib では 8.0 GB → 3.1 GB）。計測日は同一機械上の他プロセスの影響で時間が変動しました。

| テスト | 宣言数 | 結果 | ⏱ | 🧠 |
| --- | --- | --- | --- | --- |
| init-prelude | 1,840 | 👍 | 0.05 s | 12.6 MB |
| reachability | 4,413 | 👍 | 3.5 s | 445 MB |
| init | 58,547 | 👍 | 2.9 s | 330 MB |
| std | 101,146 | 👍 | 6.4 s | 553 MB |
| con-leche | 36,747 | 👍 | 24.1 s | 3.9 GB |
| navier-stokes-euler | 126,468 | 👍 | 22.4 s | 1.1 GB |
| cslib | 401,985 | 👍 | 24.1 s | 1.3 GB |
| cedar | 146,058 | 👍 | 10.1 s | 872 MB |
| mathlib | 721,845 | 👍 | 95 s | 3.2 GB |

## 他カーネルとの比較

2026-12-13 に同一機械（上記）上で、AITP と Lean 4.35 ツールチェイン同梱の他カーネルバイナリを同一 NDJSON 入力で比較しました。計測は外部 wall-clock と最大 RSS で、各カーネル1回ずつ（init-prelude は3回の中央値）です。使用スレッドは AITP が入力サイズにより自動（上記 `AITP_THREADS` の既定。init-prelude は2、reachability と init は全コア）、公式 leanchecker と lean4lean が1、nanoda と con-leche / con-ron が4です。con-leche と con-ron は `--verified` モードで実行しました。

大規模テストの比較（⏱ は経過時間、🧠 は最大 RSS）:

| テスト | AITP | 公式 | nanoda | lean4lean | con-leche | con-ron |
| --- | --- | --- | --- | --- | --- | --- |
| init-prelude | 0.05 s / 12.6 MB | 0.30 s / 106 MB | 0.075 s / 8.4 MB | 0.33 s / 31 MB | 0.27 s / 23 MB | 0.18 s / 60 MB |
| reachability | 3.5 s / 445 MB | 61 s / 1.7 GB | 16 s / 2.3 GB | 誤って拒否（1.0 s） | 39 s / 4.8 GB | 21 s / 2.9 GB |
| init | 2.9 s / 330 MB | 117 s / 607 MB | 29 s / 539 MB | 166 s / 531 MB | 54 s / 537 MB | 27 s / 734 MB |
| cedar | 10.1 s / 872 MB | 256 s / 1.5 GB | 600 s 超でタイムアウト | 未計測 | 未計測 | 17.2 s / 1.0 GB（decline） |

init-prelude の RSS では nanoda（8.4MB）に劣りますが、それ以外は計測した全ケースで AITP が最速で、RSSも最小です。

参考として、2026-12-11 に負荷の高い環境で計測した配布アーカイブ全件（238件）の合計は次のとおりでした（他カーネルはタイムアウトした実行を除く）。現在の AITP は上記のとおりさらに高速化しています。

| カーネル | 正解（👍/✋） | 👍 合計 ⏱ | ✋ 合計 ⏱ | 👍 タイムアウト（>120 s） | 👍 最大 🧠 |
| --- | --- | --- | --- | --- | --- |
| AITP | 140/98 | 5.8 s | 13.1 s | 0 | 184 MB |
| 公式 leanchecker | 138/98 | 483 s | 214 s | 2 | 4.3 GB |
| nanoda | 129/92 | 325 s | 82 s | 2 | 4.4 GB |
| lean4lean | 134/97 | 351 s | 55 s | 1 | 4.2 GB |
| con-leche | 129/98 | 308 s | 131 s | 2 | 4.6 GB |
| con-ron | 129/98 | 337 s | 93 s | 2 | 5.8 GB |

`perf/` のケースでは、例えば `magma-list-deep-n36` は AITP が 0.15 s で完了します（2026-12-11 計測では他カーネルはすべて 120 s の上限に達しました）。`gf3-matrix-product` も AITP が 0.76 s に対し、公式は 8.0 s、nanoda は 15.9 s、con-leche は 31.9 s、con-ron は上限超過でした（いずれも 2026-12-11 計測）。なお nanoda と lean4lean の判定の差には、ツールチェイン同梱バイナリの設定依存の可能性もあるため、各プロジェクトの最新ビルドでの再計測が必要です。
