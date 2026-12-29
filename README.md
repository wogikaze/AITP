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
| `AITP_REPORT=0` | 1 GiB 以上の入力で標準エラーに出す要約 1 行を止める |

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
2026-12-29 時点で小テスト 491 件（musl release）と大型 9 件に誤受理・誤拒否・判定保留はない。
性能は GCE `c4-standard-8`（`scripts/arena-build.sh` PGO、デフォルト設定）で 2 回以上計測した中央値。

| データセット | 命令数 (`instructions:u`) | 時間 | 最大 RSS |
|---|---:|---:|---:|
| 大型 9 件合計 | 531.30 G | 17.03 s | 677.5 MiB |
| reachability | 5.10 G | 0.20 s | 53.8 MiB |
| init | 14.40 G | 0.47 s | 146.2 MiB |
| std | 25.45 G | 0.83 s | 177.7 MiB |
| cedar | 37.30 G | 1.23 s | 196.4 MiB |
| con-leche | 32.80 G | 1.09 s | 256.6 MiB |
| navier-stokes-euler | 67.40 G | 2.09 s | 280.6 MiB |
| cslib | 92.95 G | 3.08 s | 358.4 MiB |
| mathlib | 255.80 G | 8.03 s | 677.5 MiB |
