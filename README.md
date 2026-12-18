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

## hc の計測

Linux x86-64、Python 3.11 以上、GNU binutils を使う。Arena と同じ環境で次を実行する。

```sh
scripts/arena-build.sh --attribution
python3 scripts/aitp-profile.py collect mathlib.ndjson --threads 8 -o target/mathlib-1
```

性能比較は各版で `scripts/arena-build.sh` を実行して `aitp` と `aitp.json` を保存し、`python3 scripts/aitp-profile.py compare target/arena base/aitp head/aitp --threads 8 --reps 5 -o target/ab-1` で交互計測する。詳細な帰属には `scripts/arena-build.sh --stacks`・`scripts/heap-build.sh` と `--all` / `--stats` / `--trace` / `--allocations` / `--locality` を併用する。

## 性能

[Lean Kernel Arena](https://arena.lean-lang.org/) の大規模テスト。
2026-12-18、GCE `c4-standard-8`（`scripts/arena-build.sh` PGO、デフォルト設定、3 回交互実行中央値）。

| データセット | 命令数 (`instructions:u`) | 時間 | 最大 RSS |
|---|---:|---:|---:|
| reachability | 5.06 G | 0.41 s | 64.9 MB |
| init | 14.97 G | 0.90 s | 137.5 MB |
| std | 25.14 G | 1.57 s | 201.1 MB |
| cedar | 39.88 G | 2.35 s | 203.0 MB |
| con-leche | 36.95 G | 2.02 s | 279.0 MB |
| navier-stokes-euler | 58.10 G | 3.76 s | 327.8 MB |
| cslib | 99.39 G | 6.90 s | 427.8 MB |

[計測結果](https://github.com/wogikaze/AITP/actions/runs/49775765865) · [再現手順・研究記録](profiling/README.md)
