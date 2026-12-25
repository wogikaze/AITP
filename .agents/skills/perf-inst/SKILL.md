---
name: perf-inst
description: >-
  Measure, profile, and reduce user-space instruction count (instructions:u)
  in AITP across Arena benchmarks. Use when investigating instruction count
  gaps against competitors (hyperlean, lean-jl, slean, etc.), hot functions,
  expensive declarations, or cache/reduction event counts.
---

# AITP 命令数 (`instructions:u`) プロファイリング手順

## 1. ベースライン計測と A/B 比較

Arena の主要指標は全スレッド合計のユーザー空間命令数 `perf stat -e instructions:u`。
必ず同一ビルド条件（Arena 条件 = `scripts/arena-build.sh` PGO、通常 = musl PGO なし）で比較する。

```sh
# Arena 準拠の PGO ビルド（出力先: target/arena-build/aitp）
# ローカルから GCP C4 VM 向けに焼く場合は TARGET_CPU=emeraldrapids を指定
scripts/arena-build.sh [TRAINING_INPUT]

# VM 上で A/B 比較・競合比較（@hyperlean, @slean, @rpylean, @lean-jl）
scripts/quick-bench.sh "target/arena-build/aitp @hyperlean" "init std cedar con-leche" 3

# Arena 条件でのフル比較（結果は target/gcp/<time>-<rev>/_results）
scripts/gcp-bench.sh run HEAD -- --exclude mathlib
python3 scripts/arena-board.py target/gcp/<run>/_results
```

## 2. 関数レベルの命令数プロファイル

### A. PMU あり環境（GCP VM 等）: `perf record -e instructions:u`
```sh
# 1. フレームポインタ + デバッグ情報あり（strip なし）で PGO ビルド
#    出力先: target/stacks-build/aitp
scripts/arena-build.sh --stacks [TRAINING_INPUT]

# 2. VM 側で perf_event_paranoid を 1 に設定
sudo sysctl -w kernel.perf_event_paranoid=1

# 3. 命令数サンプリング（100 万命令ごと、FP コールグラフ）
perf record -e instructions:u -c 1000000 -g --call-graph fp -o perf-inst.data -- \
  <bin> <input.ndjson>

# 4. Self / Inclusive を確認
perf report -i perf-inst.data --no-children --stdio | head -n 60
perf report -i perf-inst.data --stdio | head -n 80
```

### B. PMU なし環境（WSL2 等）: `valgrind --tool=callgrind`
決定的で 0.1% 単位の比較に強い。1 スレッド（`AITP_THREADS=1`）＋ dynamic glibc ビルドで回す。

```sh
# 1. デバッグ情報あり・strip なしで glibc ビルド
RUSTFLAGS="-Ctarget-cpu=x86-64-v3" \
CARGO_PROFILE_RELEASE_STRIP=false CARGO_PROFILE_RELEASE_DEBUG=1 \
  cargo build --release --target x86_64-unknown-linux-gnu --target-dir target/cg-build

# 2. callgrind 実行
AITP_THREADS=1 valgrind --tool=callgrind \
  --callgrind-out-file=target/callgrind.out -- \
  target/cg-build/x86_64-unknown-linux-gnu/release/aitp <input.ndjson>

# 3. Self Ir + 呼び出し回数（再帰マージ済み）を集計
python3 scripts/cg-agg.py target/callgrind.out 60

# 4. Inclusive Ir を集計
callgrind_annotate --inclusive=yes target/callgrind.out | head -n 80
```
注意: valgrind は `rep stos`/`rep movs` を 1 反復 = 1 Ir として数えるため、実 CPU との比較時は `memset`/`memcpy` 分を差し引いて解釈する。

## 3. 宣言レベル・カーネルイベントレベルの内訳

### 宣言ごとの `instructions:u`（常時利用可能、PMU あり環境）
```sh
AITP_DECL_COST=target/decl_cost.tsv <bin> <input.ndjson>
# コスト上位 30 宣言（line<TAB>cost<TAB>name<TAB>unit）
sort -t$'\t' -k2 -nr target/decl_cost.tsv | head -n 30
```
PMU が使えないマシンでは自動で `ns` にフォールバックする（`src/declcost.rs`）。

### ステップ数・キャッシュヒット率（`--features profile`）
```sh
cargo build --release --features profile --target-dir target/prof-build
AITP_PROF=table AITP_PROF_OUT=target/prof.txt \
  target/prof-build/x86_64-unknown-linux-musl/release/aitp <input.ndjson>
```
`hc_steps`, `beta`, `iota`, `delta`, `unfold`, `hc_clear`, `hc_partial_clear`, `derive.rules/fires/fail`, および各キャッシュ（`eval`, `ty`, `core`, `wh`, `delta`, `equal`, `free`, `ids`, `eids`）の hit/miss を確認する。

### 特定宣言の変換・WHNF トレース（`--features attribution`）
```sh
scripts/arena-build.sh --attribution [TRAINING_INPUT]
mkdir -p target/decl-trace
AITP_ATTR_DIR=target/decl-trace \
AITP_HC_STATS=1 \
AITP_HC_TRACE_DECL=<宣言名または行番号> \
  target/profile-build/aitp <input.ndjson>
```
`decls.ndjson`（宣言単位の `instr`, `steps`, `hc.counts/hist/sizes`）と `trace.ndjson`（変換・WHNF ステップごとの判断と inclusive 命令数）で無駄な unfold / iota / 再評価を特定する。

### ヒープ保持量と命令数のトレードオフ確認（VM）
```sh
scripts/heap-sweep.sh <bin> "init std con-leche cedar" "d 190000 400000 1000000"
```

## 4. 検証と後始末

作業用ビルド（`target/arena-build`, `target/stacks-build`, `target/cg-build`, `target/prof-build`, `target/profile-build`）とプロファイルファイルを削除し、回帰 0 件を確認する:
```sh
cargo test
cargo test --features profile
python3 scripts/run-arena.py target/arena --no-large --skip 'bad/perf/ite-taken-branch-bad*'
```
