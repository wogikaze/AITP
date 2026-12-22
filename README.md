# AITP

Rust 製の Lean 4 独立カーネル。エクスポート済みの宣言を高速・省メモリで並列検査する。
lean4export 3.1/3.2 の NDJSON、独自 NDJSON、susz に対応。Lean ソースの elaboration は行わない。

## ビルド・実行

Linux (x86-64)、Rust、zig または musl-tools が必要。

```sh
rustup target add x86_64-unknown-linux-musl
cargo build --release
target/x86_64-unknown-linux-musl/release/aitp input.ndjson
```

標準入力はファイル名に `-` を指定する。終了コードは 0: 受理、1: 拒否、2: 判定保留。

| 環境変数 | 用途 |
|---|---|
| `AITP_THREADS` | ワーカー数 |
| `AITP_FUEL` | 宣言ごとの計算量上限 |
| `AITP_DIAG=basic` | 進捗表示 |

## テスト

```sh
cargo test
mkdir -p target/arena
curl -fsSL https://arena.lean-lang.org/lean-arena-tests.tar.gz | tar -xz -C target/arena
python3 scripts/run-arena.py target/arena
```

仕様の境界事例（`tests/spec-diff/*.lean`）は Lean v4.36.0 で書き出し、公式カーネルと Lean4Lean と突き合わせる。`--save` で `cargo test` 用の fixture を更新する。

```sh
python3 scripts/spec-diff.py --binary target/x86_64-unknown-linux-musl/release/aitp
```

## 性能

[Lean Kernel Arena](https://arena.lean-lang.org/)（Lean 4.38.0-rc1）。
2026-12-23 時点で小テスト 480 件（musl release）と大型 9 件に誤受理・誤拒否・判定保留はない。
性能は GCE `c4-standard-8`（`scripts/arena-build.sh` PGO、デフォルト設定）で 2 回以上計測した中央値。

| データセット | 命令数 (`instructions:u`) | 時間 | 最大 RSS |
|---|---:|---:|---:|
| 大型 9 件合計 | 481.61 G | 19.44 s | 817.8 MiB |
| reachability | 4.96 G | 0.20 s | 62.1 MiB |
| init | 12.92 G | 0.50 s | 162.5 MiB |
| std | 22.53 G | 0.89 s | 200.9 MiB |
| cedar | 33.06 G | 1.34 s | 222.5 MiB |
| con-leche | 27.27 G | 1.08 s | 289.4 MiB |
| navier-stokes-euler | 57.14 G | 2.25 s | 338.1 MiB |
| cslib | 85.90 G | 3.59 s | 405.5 MiB |
| mathlib | 237.74 G | 9.57 s | 817.8 MiB |
