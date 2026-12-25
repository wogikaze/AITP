---
name: perf-rss
description: >-
  Measure, attribute, and reduce peak RSS (VmHWM / max_rss) in AITP on Arena
  benchmarks (mathlib, cslib, cedar, small tests) and compare against Arena
  competitors. Use when diagnosing memory growth, RSS regressions, allocator
  retention, page residency, or competing on Arena max_rss.
---

# AITP RSS プロファイリング・削減手順

## 1. ベースライン計測と競合比較

同一条件でのみ比較する（[AGENTS.md](../../../AGENTS.md)）。
- **Arena 条件**: `scripts/arena-build.sh`（nix rustc・ホストターゲット・static non-PIE glibc・Init PGO）
- **通常 release**: `cargo build --release`（`x86_64-unknown-linux-musl`・mimalloc・PGO なし）

### ローカル計測（複数回）
```sh
/usr/bin/time -v <bin> <input.ndjson>
```
`Maximum resident set size (kbytes)` と `Minor/Major page faults` を確認する。

### VM 上での A/B 比較・Arena 比較
```sh
# ビルド済みバイナリ同士や登録済み競合 (@slean, @hyperlean 等) の A/B 比較
scripts/quick-bench.sh "bin_a bin_b" "init std cslib mathlib" 3

# Arena 条件でのフル比較（結果は target/gcp/<time>-<rev>/_results）
scripts/gcp-bench.sh run HEAD -- --test mathlib

# 競合との差分一覧（max_rss 負け順）
python3 scripts/arena-board.py target/gcp/<run>/_results

# 最新の公開 Arena 結果を取得（mathlib の RSS / wall / instructions 確認）
python3 scripts/arena-table.py
```

## 2. ピーク RSS の内訳を特定する（`--features attribution`）

AITP には `/proc/self/status`・`smaps_rollup`・`/proc/self/pagemap`・アロケータ統計・バックトレースサンプリングを同時記録する計装がある。

### ビルド
```sh
# Arena 準拠（static non-PIE glibc + PGO + debug + frame pointers）
# 出力先: target/profile-build/aitp
scripts/arena-build.sh --attribution [TRAINING_INPUT]

# musl + mimalloc 条件で調査する場合
cargo build --release --features attribution \
  --target x86_64-unknown-linux-musl --target-dir target/attr-musl
```

### 実行
```sh
mkdir -p target/rss-prof
AITP_ATTR_DIR=target/rss-prof \
AITP_ALLOC_FILE=target/rss-prof/alloc.bin \
AITP_ALLOC_PERIOD=1048576 \
target/profile-build/aitp <input.ndjson>
```

主な環境変数:
| 環境変数 | 効果 |
|---|---|
| `AITP_ATTR_DIR=<dir>` | `memory.ndjson` / `decls.ndjson` / `trace.ndjson` を出力 |
| `AITP_ADDRESS_MAP=1` | 各テーブルの仮想アドレスも記録 |
| `AITP_HC_STATS=1` | `memo` の非ゼロ率や eviction 前後ページ常駐量も記録 |
| `AITP_ALLOC_FILE=<path>` | `AITP_ALLOC_PERIOD` バイト（既定 1 MiB）ごとに確保コールスタックをバイナリ記録 |
| `AITP_MI_STATS=<path>` | musl ビルド終了時に mimalloc 詳細統計をダンプ |

### `memory.ndjson` の見方

1. **まず `RssAnon` vs `RssFile` vs アロケータ未返却を切り分ける**（`event == "rss"`、50 ms 周期 + `start`/`finish`）:
   - `VmRSS`, `VmHWM`, `RssAnon`, `RssFile`, `RssShmem`, `Pss`, `AnonHugePages`
   - `input_rss_kib`（入力ファイル mmap の常駐量）と `input_mmap_bytes`（仮想マップ量）
   - `heap`:
     - glibc (`mallinfo2`): `arena_bytes`, `in_use_bytes`, `free_bytes`, `mmap_bytes`, `releasable_bytes`
     - mimalloc (`mi_process_info`): `commit_bytes`, `peak_commit_bytes`, `page_faults`
2. **ピーク更新瞬間のテーブル内訳を見る**:
   - `event == "loaded"`（読み込み直後の `arena` / `slabs` / `ndjson` / `susz`）
   - `event == "scheduler"`（`workers`, `tasks`, `task_bytes`）
   - `event == "tables"` で `new_hwm == true` のレコード（`/proc/self/pagemap` から実常駐量 `resident_bytes` が算出される）
   - `event == "clear"`（`worker_renewal` 等のクリア直前テーブル）

簡易集計ワンライナー例:
```sh
python3 -c '
import json, sys
rows = [json.loads(l) for l in open(sys.argv[1])]
rss = [r for r in rows if r.get("event") == "rss"]
peak = max(rss, key=lambda r: r.get("VmRSS") or 0)
print("PEAK RSS:", {k: peak.get(k) for k in ("ts_ns","phase","VmRSS","VmHWM","RssAnon","RssFile","AnonHugePages","input_rss_kib","heap")})
hwms = [r for r in rows if r.get("event") == "tables" and r.get("new_hwm")]
if hwms:
    last = hwms[-1]
    print("LAST HWM TABLES (line", last["line"], last["name"], "hwm_kib", last["hwm_kib"], "):")
    for k, v in last["tables"].items():
        if isinstance(v, dict) and ("resident_bytes" in v or "payload_bytes" in v):
            print(f"  {k:16s} payload={v.get(\"payload_bytes\",0)/1e6:7.2f}MB resident={((v.get(\"resident_bytes\") or 0)/1e6):7.2f}MB")
' target/rss-prof/memory.ndjson
```

### `alloc.bin`（`AITP_ALLOC_FILE`）のフォーマット
1 レコード = 36 × `u64`（288 バイト、リトルエンディアン）:
`[tid, bytes, weight, op(0=alloc, 1=zeroed, 2=realloc), ip0..ip31]`。
`weight * AITP_ALLOC_PERIOD` が推定確保バイト数。上位 IP を `llvm-symbolizer -e target/profile-build/aitp` または `addr2line -Cfie target/profile-build/aitp` で解決する。

## 3. 補助ツール

- **ヒープ上限スイープ（VM）**: `AITP_HC_HEAP` ごとの `instructions:u` / wall / RSS を測る:
  ```sh
  scripts/heap-sweep.sh <bin> "init cslib mathlib" "d 100000 190000 300000"
  ```
- **アロケーション回数・サイズクラス内訳（`--features profile`）**:
  ```sh
  cargo build --release --features profile --target-dir target/prof-build
  AITP_PROF=table AITP_PROF_OUT=target/prof.txt \
    target/prof-build/x86_64-unknown-linux-musl/release/aitp <input.ndjson>
  ```
  注意: `--features profile` は `CountingAllocator`（`std::alloc::System` ラッパー）に切り替わるため、ピーク live bytes の把握には使えるが、**実測 RSS 自体は本番（mimalloc / glibc `mallopt`）と挙動が異なる**。

## 4. AITP 固有の RSS チェックポイント

- **並列ワーカー数**: `AITP_THREADS` に比例してワーカーごとの `Hc` ヒープ（`val`/`memo`/`args`/`env`/`eval`）が並列に常駐する
- **Arena compaction / eviction**: `src/scheduler.rs` の `file_budget`・gap eviction・`AITP_COMPACT_FORCE`・`O_TMPFILE` proof-only slab の `RssFile`
- **アロケータ返却**: glibc の `mallopt(M_MMAP_THRESHOLD / M_TRIM_THRESHOLD)`・`malloc_trim`、musl の `MIMALLOC_PURGE_DELAY`（`src/main.rs`）
- **THP**: `PR_SET_THP_DISABLE`（`src/main.rs` の `heap_pages`）による `AnonHugePages` 増加の有無

## 5. 検証と後始末

変更後は作業用ビルド（`target/profile-build`, `target/prof-build`, `target/rss-prof` 等）を削除し、以下で回帰 0 件を確認する:
```sh
cargo test
cargo test --features profile
python3 scripts/run-arena.py target/arena --no-large --skip 'bad/perf/ite-taken-branch-bad*'
```
