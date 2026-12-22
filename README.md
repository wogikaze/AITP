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
2026-12-22 時点で小テスト 442 件（musl release）と大型 9 件に誤受理・誤拒否・判定保留はない。
性能は GCE `c4-standard-8`（`scripts/arena-build.sh` PGO、デフォルト設定）で 2〜3 回計測した中央値。

| データセット | 命令数 (`instructions:u`) | 時間 | 最大 RSS |
|---|---:|---:|---:|
| 大型 9 件合計 | 520.76 G | 25.42 s | 1236.2 MiB |
| reachability | 4.83 G | 0.22 s | 77.6 MiB |
| init | 12.47 G | 0.64 s | 416.4 MiB |
| std | 23.25 G | 1.13 s | 447.1 MiB |
| cedar | 33.15 G | 1.73 s | 546.0 MiB |
| con-leche | 28.44 G | 1.52 s | 530.6 MiB |
| navier-stokes-euler | 59.12 G | 2.97 s | 528.2 MiB |
| cslib | 93.72 G | 4.58 s | 636.1 MiB |
| mathlib | 265.65 G | 12.62 s | 1236.2 MiB |
