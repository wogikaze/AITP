---
name: perf-wall
description: >-
  Measure and profile wall-clock time, parallel scaling, serial bottlenecks,
  kernel/page-fault overhead, and slow declarations in AITP. Use when
  investigating wall time regressions, low CPU utilization, thread contention,
  or long-tail declarations.
---

# AITP Wall-Clock プロファイリング手順

## 1. 計測ルールと A/B 比較

- Arena 本番の wall time は Namespace runner（`nscloud-ubuntu-22.04-amd64-8x16`）で決まる。GCP VM（`c4-standard-8` 等）では競合との絶対比がずれるため、**VM では AITP 同士の相対比較**に使う。
- 計測前にページキャッシュを温める（特に新規 VM や起動直後: `cat <input.ndjson> >/dev/null`）。
- 同一条件（`scripts/arena-build.sh` PGO 同士、または通常 musl release 同士）で複数回計測する。

```sh
# ローカル: Elapsed / User / System / CPU% / page faults を確認
/usr/bin/time -v <bin> <input.ndjson>

# VM 上の A/B 比較（wall, instructions:u, max RSS を同一実行で取得）
scripts/quick-bench.sh "bin_a bin_b" "init std cslib mathlib" 3

# 最新の公開 Arena の mathlib wall 順位を確認
python3 scripts/arena-table.py
```

## 2. まず直列区間・並列度・カーネル時間を切り分ける

`/usr/bin/time -v` の出力から方向性を決める:
- **System time が大きい**（例: CPU 時間の 5% 以上）→ ページフォルト（`wp_page_copy` / `do_shared_fault`）、`O_TMPFILE` dirty folio ロック、`MADV_DONTNEED`、`munmap` を疑う → §4 のカーネルスタック付き `perf record` へ。
- **User / Elapsed がコア数より低い** → ロード・compaction・`seed` 等の直列フェーズ、または末尾の巨大宣言（tail latency）・ワークスティーリング待ちを疑う → §3 へ。
- **全コア張り付きで User が支配的** → 命令数削減またはキャッシュミス削減 → `perf-inst` スキルと §4 を併用。

## 3. 並列バランス・フェーズ・遅い宣言の観測

### ワーカー稼働・キュー待ち・最長宣言（`--features attribution`）
```sh
scripts/arena-build.sh --attribution [TRAINING_INPUT]
mkdir -p target/wall-prof
AITP_ATTR_DIR=target/wall-prof target/profile-build/aitp <input.ndjson>
```
- `memory.ndjson` の `event == "worker"`: 各ワーカーの `lifetime_ns`, `check_ns`, `queue_wait_ns`, `claim_ns`, `steals`, `chunk_sizes`, `longest_ns`, `longest_line` を比較し、負荷偏りや直列ギャップを特定する。
- `decls.ndjson`: `ns` 降順でソートして tail latency の原因宣言を特定する。

### Perfetto タイムラインとスパン統計（`--features profile`）
```sh
cargo build --release --features profile --target-dir target/prof-build
AITP_PROF=table AITP_PROF_OUT=target/prof.txt \
AITP_PERFETTO_TRACE=target/trace.json \
  target/prof-build/x86_64-unknown-linux-musl/release/aitp <input.ndjson>
```
- `target/prof.txt`: スパン別の `self_ns` / `inclusive_ns` / `max_ns`、宣言レイテンシの mean / p50 / p90 / p95 / p99 / max。
- `target/trace.json`: Chrome Trace 形式（https://ui.perfetto.dev でスレッド別タイムライン表示）。

### 実行時診断・ストール検出（常時利用可能）
```sh
AITP_DIAG=basic <bin> <input.ndjson>
# 詳細（1ms サンプリング・遅い宣言ログ; フェーズスタックはメインスレッド中心）
AITP_DIAG=detailed AITP_DIAG_SLOW=0.5 AITP_DIAG_LOG=target/diag.ndjson <bin> <input.ndjson>
```

## 4. CPU 時間・カーネル時間のホットスポット計測

### VM 上で `perf record`（推奨）
```sh
# 1. フレームポインタ + デバッグ情報あり（strip なし）で PGO ビルド
#    出力先: target/stacks-build/aitp
scripts/arena-build.sh --stacks [TRAINING_INPUT]

# 2. VM 側で perf を許可（カーネルスタックも見る場合は kptr_restrict=0 も設定）
sudo sysctl -w kernel.perf_event_paranoid=1
# カーネル関数まで解像する場合:
# sudo sysctl -w kernel.perf_event_paranoid=-1 kernel.kptr_restrict=0

# 3. CPU 時間（wall に直結するホットスポット、メモリ待ち含む）を採取
perf record -e cpu-clock -F 999 -g --call-graph fp -o perf-wall.data -- \
  <bin> <input.ndjson>

# 4. 集計（self / inclusive）
perf report -i perf-wall.data --no-children --stdio | head -n 60
perf report -i perf-wall.data --stdio | head -n 80
```
`perf record -e instructions:u` の割合と比較して `cpu-clock` 割合が跳ねている関数は **メモリ帯域・LLC ミス・ロック待ち律速**（例: `h_eval_const_miss` 等）。

### `perf` が使えない環境（WSL 等）でのフォールバック: `AITP_PROFILE` (SIGPROF)
[AGENTS.md](../../../AGENTS.md) に従い、**必ず `RUSTFLAGS="-C force-frame-pointers=yes"` と別の `--target-dir`** でビルドする（通常ビルドを汚さない）。
```sh
RUSTFLAGS="-C force-frame-pointers=yes" \
CARGO_PROFILE_RELEASE_DEBUG=1 CARGO_PROFILE_RELEASE_STRIP=false \
  cargo build --release --target-dir target/sigprof-build

AITP_PROFILE=target/sigprof.bin \
  target/sigprof-build/x86_64-unknown-linux-musl/release/aitp <input.ndjson>
```
出力形式（`src/sampler.rs`）: 実行ファイルの `map ...` 行＋`sigprof-v2\n` の後に 65 × `u64`（520 バイト）のバイナリレコード `[tid, rip, caller0..caller62]` が続く。

## 5. 検証と後始末

作業用ビルド（`target/stacks-build`, `target/profile-build`, `target/prof-build`, `target/sigprof-build`）とプロファイルファイルを削除し、回帰 0 件を確認する:
```sh
cargo test
cargo test --features profile
python3 scripts/run-arena.py target/arena --no-large --skip 'bad/perf/ite-taken-branch-bad*'
```
