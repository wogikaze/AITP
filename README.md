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

## 性能

[Lean Kernel Arena](https://arena.lean-lang.org/) の大規模テスト。
2026-12-16、GCE c4-standard-8、AITP `e5abc4d`、4 スレッド。

| データセット | 時間 | 最大 RSS |
|---|---:|---:|
| Init | 0.97 s | 191 MiB |
| Std | 1.57 s | 293 MiB |
| Cedar | 2.57 s | 406 MiB |
| Mathlib | 27.47 s | 2.50 GiB |

[計測結果](https://github.com/wogikaze/AITP/actions/runs/49775765865) · [再現手順・研究記録](profiling/README.md)
