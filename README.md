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
| `AITP_UNINDEXED_ARENA` | ベースアリーナのハッシュコンシングを無効化するか（`1`=常時無効、`0`=常時有効、それ以外は並列直接ロード時（1 MiB以上のファイルを2ワーカー以上で検査する場合）と、16 MiB以上の標準入力で自動） |
| `AITP_FAST_SCAN` | 1 MiB以上のNDJSONファイルの並列直接ロードを無効化するには `0` |
| `AITP_FORCE_WORKERS` | 宣言数によらずワーカー数を使います（`1`） |
| `AITP_SESSION_NODES` | NbEセッションを維持するノード数の上限（既定32768、0でセッション無効） |
| `AITP_MMAP` | susz/NDJSONの大規模ファイルのmmapを無効化するには `0` |
| `AITP_NDJSON_LAZY` | 大規模NDJSONで、1つの定理の証明だけが使う式をベースアリーナに置かず、検査時にファイルから読み直します（`1`）。最大RSSは減り、命令数は増えます |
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

## hc の計測

Linux x86-64、Python 3.11 以上、GNU binutils を使います。Arena と同じ環境で次を実行します。

```sh
scripts/arena-build.sh --attribution
python3 scripts/aitp-profile.py collect mathlib.ndjson --threads 8 -o target/mathlib-1
```

- `samples.folded` は別実行の TID 別スタックです。`perf record` の `instructions:u` を使い、PMU がなければ SIGPROF に切り替えます。`run.json` に方式・周期・ビルド・入力ハッシュを保存します。
- `decls.ndjson` は宣言ごとの判定経路・ステップ・時間・命令数です。PMU が読めない場合は `instr: null` です。`--stats` で hc のヒット数・生成数・展開回数、`--trace 123` で指定行または内部名の直近 4096 件の判断を `trace.ndjson` に記録します。
- `memory.ndjson` は約 50 ms ごとのプロセス RSS・PSS と宣言境界のテーブル情報です。`tid` と `ts_ns` で同じ実行の宣言に結合できます。`payload_bytes` は容量から計算した概算で、共有領域は重複して加算しません。`new_hwm` はピーク更新を最初に観測した境界です。

性能比較には各版で `scripts/arena-build.sh` を実行し、`aitp` と `aitp.json` を一緒に保存します。`python3 scripts/aitp-profile.py compare target/arena base/aitp head/aitp --threads 8 --reps 5 -o target/ab-1` で実行順を交互に変え、正誤を確認して中央値と比を `summary.json` に出します。小規模だけなら `--no-large` を付けます。

### 詳細な帰属

```sh
scripts/arena-build.sh --stacks
scripts/heap-build.sh
python3 scripts/aitp-profile.py collect example.ndjson --threads 8 --trace 123 --all --stack-binary target/stacks-build/aitp -o target/detail
python3 scripts/aitp-profile.py batch good/*.ndjson bad/*.ndjson --reps 50 --threads 4 -o target/tiny
```

`--stacks` は計測フックを外したスタック採取用、`heap-build.sh` は musl + mimalloc 統計専用です。PGO の訓練入力は `--attribution` と `--stacks` で揃えます。各実行の TID・アドレスはその実行内でのみ有効です。

- `instructions.ndjson` と `costs.json` に PC・ソース・逆アセンブルと分類を出します。境界チェックは panic に分岐する比較・分岐を検出し、レジスタ経由の転送候補は `copy_candidate` に分けます。分類は推定です。命令数の実測には `perf stat` を使います。
- `--stats` で `hc.json` に宣言経路、キャッシュ、展開、クリア、worker の待ち時間・チャンク・終了時刻の差を集計します。標準マップのキー比較数は実測、探索グループ数は推定です。`--trace` の `cost` は計測処理を含む親子区間で、子のコストを含みます。
- `peak.json` は HWM 更新時までに記録した各 worker の直近の境界と最大実測 RSS を示します。`resident_bytes` は常駐ページと確保範囲の重なるバイト数です。pagemap が読めないときは null です。`--stats` でページ解放前後の値も記録します。
- `--allocations` は要求バイト数に応じて割り当て元をサンプルし、`allocations.folded` に推定要求量を出します。`--heap-binary target/heap-build/aitp` で別実行の `heap/mimalloc.txt` とメモリ時系列を保存します。
- `--locality` は cache・dTLB ミスと遅いロードを別々に採取します。`--load-event` で CPU に合わせてイベントを指定できます。各 `locality.ndjson` の帰属は同一実行の TID・時刻・アドレス範囲を照合した推定です。非対応イベントは `run.json` に記録します。
- `--all` は上記の追加計測と、Valgrind があれば `--callgrind` も実行します。命令・キャッシュのシミュレーションは非常に遅いため、小さい入力向けです。
- `batch` は同一プロセスで入力ごとに新しい検査スレッドを使います。`bad/` 配下と `*-bad` は拒否を期待します。`run.json` に起動時間、`batch.ndjson` にスレッド起動、検査時間、検査中の入力 mmap 時間、minor/major fault 数を記録します。

## Lean Kernel Arena

```sh
mkdir -p target/arena
curl -fsSL https://arena.lean-lang.org/lean-arena-tests.tar.gz -o target/arena/tests.tar.gz
tar -xzf target/arena/tests.tar.gz -C target/arena
cargo build --release
python3 scripts/run-arena.py target/arena
```

`cargo build --release` の成果物は musl バイナリ（`target/x86_64-unknown-linux-musl/release/aitp`）です。実行スクリプトはこのパスを自動で検出します。

小さい入力で最大 RSS を抑えるには、Linux で次の任意ビルドを使えます。通常のビルドを上書きせず、`tests/fixtures/*.ndjson` の検査で実行された関数をリンカーで近くに配置します。

```sh
rustup component add llvm-tools
scripts/layout-build.sh target/layout/aitp
python3 scripts/run-arena.py target/arena --checker target/layout/aitp --no-large
```

通常のビルド環境に加えて Python 3 と GNU binutils が必要です。`perf` が利用できる場合は標準ライブラリなどの実行箇所もサンプリングします。無効にするには `AITP_LAYOUT_SAMPLES=0` を指定します。出力パスの後に学習用 NDJSON ファイルを列挙すると、既定の入力を置き換えられます。実行ファイルのページキャッシュの状態で RSS が変わるため、比較時には両ビルドを同じ条件で複数回計測してください。

lean-kernel-arena は AITP を `scripts/arena-build.sh` でビルドします（`profiling/aitp-arena-checkers/*.yaml` の `build`）。arena の nix シェルの rustc（`flake.lock` で固定。2026-12-16 時点で 1.99.1、LLVM 23.1.6）を使い、ホスト向け（glibc）に `-Ctarget-cpu=native` でビルドします。PGO は gruszka や leck-kernel と同じく、ビルドの途中で学習します。Lean 4.36.0 の `leanexport` で `Init` をエクスポートし、計測用ビルドで検査して得たプロファイルで最終ビルドをします。プロファイルは毎回同じコンパイラと同じソースから作るので、LLVM の版の不一致や古いプロファイルは起きません。どれかの関数のプロファイルが合わなければ、スクリプトは失敗します。ビルドには 6 分ほどかかり、成果物は `target/arena-build/aitp` です。arena の nix の rustc には musl の標準ライブラリがないので、arena 向けは glibc 版です。glibc は静的にリンクします（動的リンクでは ld.so と libc.so の分、小さい入力の最大 RSS が約 1.3 MB 増え、musl より大きくなります）。arena の nix シェルには `libc.a` がないので、arena の `flake.lock` が固定する nixpkgs から `glibc.static` を取得し、C コンパイラの glibc と同じものだけを使います。arena の外でビルドするときは `ARENA_DIR` で arena のチェックアウトを指定します。非 PIE（`-Crelocation-model=static`）でリンクし、起動時の自己再配置を省きます。このとき gcc が使う `crtbeginT.o` は、起動のたびに libgcc の巻き戻し機構へ `.eh_frame` を登録し、7,000 を超える FDE を走査します（1 回あたり約 40 万命令で、小さいテストの検査全体より多い）。そこで `-B` で `crtbeginS.o` に差し替えます。巻き戻しは PIE や動的リンクと同じく、`PT_GNU_EH_FRAME` から FDE を探します。

```sh
ARENA_DIR=../lean-kernel-arena nix develop ../lean-kernel-arena -c bash scripts/arena-build.sh
```

引数に学習用の NDJSON を渡すと、`Init` のエクスポートを省けます。`RUSTFLAGS` は両方のビルドの rustc フラグを置き換えます（既定は `-Ctarget-cpu=native`）。rustup の rustc でも動きます（`rustup component add llvm-tools` が必要）。通常の `cargo build --release` は、PGO なしの musl ビルドです。

配布アーカイブには `mathlib` など 10 MB を超えるケースが含まれません。これらは [lean-kernel-arena](https://github.com/leanprover/lean-kernel-arena) のリポジトリで生成します。AITP と同じ階層に置くと、実行スクリプトが自動で検出します（場所は `--arena-repo` で指定できます）。

```sh
git clone --depth 1 https://github.com/leanprover/lean-kernel-arena ../lean-kernel-arena
(cd ../lean-kernel-arena && uv run lka.py build-test init std reachability cedar)
python3 scripts/run-arena.py target/arena --only 'large/*'
```

リポジトリで宣言されていても未生成の大規模テストは ⬜ として表示します。`--skip 'large/mathlib*'` で個別に除外でき、`--no-large` を付けると大規模テストをすべて除外します。大規模テストの時間上限には、テスト宣言の `timeout` を使います。

結果は [arena.lean-lang.org](https://arena.lean-lang.org/) と同じ形式で表示されます。端末には、チェッカー行（✋ と 👍 それぞれの ✅ ❌ 🚫、合計時間 ⏱、最大メモリ 🧠）と、グループ別のテスト表（Expected、Result、⏱、🧠）が出ます。`perf/` と不一致のケースは個別に表示し、`--details` を付けるとすべてのケースを表示します。ケース別の判定、実行時間、最大メモリ使用量（最大 RSS）、診断は `target/arena/results.tsv` に保存され、同じ内容の HTML レポートが `target/arena/report.html` に出力されます。`--render-only` を付けると、テストを実行せずに既存の TSV から表示だけを作り直します。期待結果との不一致や判定保留がある場合、実行スクリプトは終了コード 1 を返します。

### Compute Engine での計測

性能は、負荷のない Compute Engine の VM（`c4-standard-8`、PMU 有効、Ubuntu 22.04）で計測します。arena 公式の計測は 8 vCPU の専用ランナーで、perf による命令数・CPU 時間・wall と、GNU time による最大 RSS を取ります。手元の機械では他プロセスの負荷やコア数の違いで、10% 未満の差を判定できません。VM は計測のたびにイメージから作り、終わったら削除します。計測していない間にかかるのは、イメージ 1 つの保存料だけです。

**プルリクエストの CI**（`.github/workflows/bench.yml`）は、その PR だけのための VM を作り、1 ジョブ限りの self-hosted runner として登録します。この VM で base と head を arena と同じ手順でビルドし、`scripts/ci-bench.py` で比べたあと、VM を削除します。比較では、配布アーカイブの小規模テストと大規模テスト（mathlib を除く）について、大規模データセットは 3 回、小規模テストは 7 回、両ビルドを交互に実行し、中央値を使います。base と head のビルドは 8 vCPU の VM 上で同時に行い、base はイメージ・コンパイラ・ホスト CPU が同じ間はキャッシュから復元します（`-Ctarget-cpu=native` のため）。分野（bugs、corner-cases、other、perf、tutorial と大規模テストの各件）ごとに、wall と命令数は合計、最大 RSS は最大値をとり、±5% 以内は変化なしとします。いずれかの指標が 10% を超えて悪化するか、base が通るテストを head が通らない（誤判定・エラー・判定保留）と、CI は失敗します。両ビルドとも通らない既存の失敗は合計から外し、件数だけを示します。結果は英語のレポートとして PR のコメントとジョブのサマリーに出ます。先頭に全体の wall・命令数・最大メモリ・正答数を置き、大規模テスト（Mermaid の棒グラフと表）、小規模テストの分野、正しさの順に続け、5% を超える変化だけを強調します。以前の実行の `results.json` からは、`--render` でレポートを作り直せます。`workflow_dispatch` では、任意のブランチを `base` と比べられます。

**他カーネルとの比較**には `scripts/gcp-bench.sh` を使います。

```sh
gcloud config set project <PROJECT>
scripts/gcp-bench.sh create --fresh   # Ubuntu から VM を作成（イメージを作り直すときのみ）
scripts/gcp-bench.sh setup            # nix・rustup・arena（upstream master）・テスト・競合チェッカーを用意
scripts/gcp-bench.sh bake             # runner を入れ、ディスクをイメージにして VM を削除
scripts/gcp-bench.sh run              # イメージから VM を作り、HEAD をビルドして全チェッカーと交互に計測、結果を取得して VM を削除
python3 scripts/parse-arena-results.py --results-dir target/gcp/<時刻>-<rev>/_results
```

`run REV -- ARGS` で、計測するコミットと `arena-interleaved.py` の引数（既定は `--exclude mathlib`）を指定できます。リポジトリが非公開なので、コミットは git bundle で VM に送ります（push は不要です）。AITP は arena と同じく、arena の nix シェルで `scripts/arena-build.sh` を使ってビルドします（それより前のコミットは、rustup 1.90.0 の musl ビルドとコミット済みのプロファイルです）。VM は遅くとも 8 時間（CI では 3 時間）で自動的に削除されます。`scripts/gcp-bench.sh tests mathlib` で mathlib のテストも追加できます。

## テスト結果

Lean Kernel Arena での結果です（2026-12-13 計測、最新コード）。✋ は拒否が期待されるケース、👍 は受理が期待されるケースです。

| 対象 | 件数 | 正解 | 誤判定 | 判定保留 |
| --- | --- | --- | --- | --- |
| 配布アーカイブ ✋（`bad/`） | 98 | 98 | 0 | 0 |
| 配布アーカイブ 👍（`good/`） | 140 | 140 | 0 | 0 |
| 大規模テスト 👍（`large/`、生成済みの 9 件） | 9 | 9 | 0 | 0 |

配布アーカイブの小規模スイート（`good/` と `bad/` の238件）について、実行スクリプトの `--no-large` 実行（`bad/perf/ite-taken-branch-bad` を除く237件、診断オフ）では、受理は合計3.36秒、拒否は合計2.04秒（最大RSSのピークは163.6MB）でした。`ite-taken-branch-bad` はスクリプトの検証対象からは外していますが、個別実行では拒否できていることを確認しています（1.69秒、144MB）。ケース1件あたりの時間の中央値は約3msです。

大規模テストの内訳は次のとおりです（2026-12-16、Compute Engine の `c4-standard-8`（8 vCPU）、AITP rev `e5abc4d`、arena `b990dc5`、[run 49775765865](https://github.com/wogikaze/AITP/actions/runs/49775765865)）。arena の `lka.py` で 9 チェッカーをテストごとに交互に 1 回ずつ実行しました。⏱ は経過時間、🧠 は最大 RSS、命令数は `perf` のユーザー空間命令数です。AITP 列は「既定 / 4 スレッド（aitp4）」です。競合列は、正解した外部チェッカー（gruszka、leck-kernel、nano-lean、nanoda、slean、con-leche、con-ron）の最小値です。計測開始時の load average は約 3.5 で、ビルド直後の負荷が残っています。命令数はその影響を受けません。生データは `profiling/raw/arena-gcp-large.json`（`scripts/gcp-arena-results.sh 49775765865` で再生成）です。

| テスト | 宣言数 | 結果 | ⏱ AITP / aitp4 | 🧠 AITP / aitp4 | 命令数 | 競合の最小 ⏱ | 競合の最小 🧠 | 競合の最小命令数 |
| --- | ---: | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| init-prelude | 1,840 | 👍 | 0.06 s / 0.03 s | 9 MiB / 10 MiB | 0.1 B | 0.03 s（slean） | 8 MiB（nanoda） | 0.1 B（leck-kernel） |
| reachability | 4,413 | 👍 | 0.27 s / 0.46 s | 88 MiB / 41 MiB | 5.3 B | 0.62 s（leck-kernel） | 338 MiB（leck-kernel） | 8.7 B（slean） |
| init | 58,547 | 👍 | 1.22 s / 0.97 s | 233 MiB / 191 MiB | 21.4 B | 1.07 s（gruszka） | 401 MiB（gruszka） | 16.8 B（leck-kernel） |
| std | 101,146 | 👍 | 2.22 s / 1.57 s | 333 MiB / 293 MiB | 36.4 B | 1.62 s（gruszka） | 493 MiB（gruszka） | 28.1 B（leck-kernel） |
| con-leche | 36,747 | 👍 | 3.18 s / 2.37 s | 512 MiB / 444 MiB | 54.7 B | 2.07 s（gruszka） | 650 MiB（gruszka） | 42.6 B（leck-kernel） |
| navier-stokes-euler | 126,468 | 👍 | 8.19 s / 6.38 s | 818 MiB / 759 MiB | 161.3 B | 3.82 s（leck-kernel） | 671 MiB（gruszka） | 65.1 B（leck-kernel） |
| cslib | 401,985 | 👍 | 10.55 s / 7.43 s | 1.03 GiB / 1019 MiB | 165.0 B | 7.94 s（leck-kernel） | 907 MiB（leck-kernel） | 110.7 B（leck-kernel） |
| cedar | 146,058 | 👍 | 3.78 s / 2.57 s | 480 MiB / 406 MiB | 55.0 B | 2.87 s（gruszka） | 567 MiB（leck-kernel） | 44.8 B（leck-kernel） |
| mathlib | 721,845 | 👍 | 31.80 s / 27.47 s | 2.54 GiB / 2.50 GiB | 590.8 B | 21.57 s（leck-kernel） | 1.58 GiB（leck-kernel） | 306.3 B（leck-kernel） |

aitp4 は init・std・cslib・cedar で経過時間が全チェッカー中最速です。reachability は AITP が経過時間・RSS・命令数のすべてで最小です。命令数は init-prelude と reachability では AITP が最少で、それ以外は leck-kernel が最少です。差が大きいのは navier-stokes-euler（2.5 倍）と mathlib（1.9 倍）です。

## 他カーネルとの比較

[分野別・全242ケースの時間と最大 RSS の比較表](profiling/arena-table.md) で、各指標の最良の競合と AITP の勝敗を確認できます。

2026-12-15 に最新ビルド（rev `3dd5bdc`、PGO プロファイル込み）で AITP を再計測しました（arena 公式ランナーの `lka.py run`、perf による命令列・CPU・wall と GNU time による最大 RSS。外部チェッカーの数値は 2026-12-14 の同一機計測のまま）。テストは配布 tarball 238件（sha256 がサイト公式定義と一致）に init / std / reachability と cedar を加えた242件で、AITP/aitp4 は本機で生成済みの mathlib も加えた 243 件を計測し、合計は共通の 242 件で集計しています。**12-15 の AITP 再計測中は同一機上の他プロセスが約 7 コアを使用する高負荷（load average 13 前後）だったため、wall と CPU は上振れを含みます。** 詳細と全分野の勝敗・目標は [profiling/2026-12-15-arena-latest-comparison.md](profiling/2026-12-15-arena-latest-comparison.md) にあります（生データは `profiling/raw/arena-local-latest.json` と `arena-site-latest.json`）。

| checker | 正解 | ⏱ 合計（242件） | CPU合計 | 命令列 | 最大 🧠 |
| --- | --- | --- | --- | --- | --- |
| AITP | 242（mathlib込み243/243） | **20.0 s** | 81.1 s | 144.5 B | 534 MiB |
| AITP (4 threads) | 242（mathlib込み243/243） | 26.3 s | **67.3 s** | **144.1 B** | **418 MiB** |
| gruszka 0.3.5 | 242 | 43.3 s | 76.3 s | 252.8 B | 1049 MiB |
| slean | 242 | 65.4 s | 149.7 s | 224.6 B | 3191 MiB |
| nano-lean | 242 | 73.3 s | 144.7 s | 202.8 B | 3298 MiB |
| nanoda | 238 (+4 decline) | 364.1 s | 692.2 s | 2312 B | 4152 MiB |
| con-ron | 233 (+8 decline) | 331.8 s | 559.4 s | 1643 B | 3336 MiB |
| con-leche | 233 (+8 decline) | 302.4 s | 602.5 s | 2137 B | 5727 MiB |
| lean4lean | 236（誤拒否6） | 840.9 s | 836.2 s | 4028 B | 7954 MiB |
| official-nightly | 242 | 734.0 s | 727.6 s | 2788 B | 7996 MiB |
| official v4.35.0 | 242 | 787.2 s | 781.5 s | 3474 B | 7978 MiB |

AITP は合計 wall 最速で、正解数は最多タイ、合計命令列（144.5 B ≤ 190 B 目標）と最大 RSS（534 MiB ≤ 550 MiB 目標）は全チェッカー中最小で目標を達成しました。小規模（237件で10.18 s、aitp4は9.31 s）と `perf/`（44件で5.60 s、aitp4は5.39 s）の wall も外部チェッカー中最速ですが、高負荷の影響で目標（6.5 s / 4.5 s）は未達です。reachability は wall・RSS・命令列すべて目標を達成しました。一方、init / std / cedar / init-prelude の命令列と RSS、init / cedar の wall、mathlib（本機初計測: 34.91 s / 2.64 GiB / 606.9 B）はまだ競合に劣ります。

公式サイト [arena.lean-lang.org](https://arena.lean-lang.org/) の最新ラウンド（2026-12-13/14、42 checker）では、gruszka / slean / nano-lean が全278テスト正解で合計58〜78 s と最速群です（AITP は未登録）。mathlib では gruszka が20.3 s / 1.84 GiB、nano-lean が命令列315.8 B と最少です。

### Intel Core Ultra 7 155H での大規模テスト

2026-12-13 に同じ機械で計測した AITP（musl 版）と Lean 4.35 同梱の各カーネルを比較します（上の Compute Engine の表とは別の計測です）。同じ NDJSON を入力し、経過時間と最大 RSS を示します。公式 leanchecker と lean4lean は1スレッド、nanoda、con-leche、con-ron は4スレッドで、con-leche と con-ron は `--verified` を使用しました。

| テスト | AITP | 公式 | nanoda | lean4lean | con-leche | con-ron |
| --- | --- | --- | --- | --- | --- | --- |
| init-prelude | 0.05 s / 12.6 MB | 0.30 s / 106 MB | 0.075 s / 8.4 MB | 0.33 s / 31 MB | 0.27 s / 23 MB | 0.18 s / 60 MB |
| reachability | 3.5 s / 445 MB | 61 s / 1.7 GB | 16 s / 2.3 GB | 誤って拒否（1.0 s） | 39 s / 4.8 GB | 21 s / 2.9 GB |
| init | 2.9 s / 330 MB | 117 s / 607 MB | 29 s / 539 MB | 166 s / 531 MB | 54 s / 537 MB | 27 s / 734 MB |
| cedar | 10.1 s / 872 MB | 256 s / 1.5 GB | 600 s 超でタイムアウト | 未計測 | 未計測 | 17.2 s / 1.0 GB（decline） |
