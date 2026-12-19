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

変換性の実験: `--features conv` で `AITP_CONV=ext,trans`・`AITP_CONV_CHECK=1`（[記録](profiling/2026-12-19-conv-strategies.md)）。

## hc の計測

Linux x86-64、Python 3.11 以上、GNU binutils を使う。Arena と同じ環境で次を実行する。

```sh
scripts/arena-build.sh --attribution
python3 scripts/aitp-profile.py collect mathlib.ndjson --threads 8 -o target/mathlib-1
```

性能比較は各版で `scripts/arena-build.sh` を実行して `aitp` と `aitp.json` を保存し、`python3 scripts/aitp-profile.py compare target/arena base/aitp head/aitp --threads 8 --reps 5 -o target/ab-1` で交互計測する。詳細な帰属には `scripts/arena-build.sh --stacks`・`scripts/heap-build.sh` と `--all` / `--stats` / `--trace` / `--allocations` / `--locality` を併用する。

## 性能

[Lean Kernel Arena](https://arena.lean-lang.org/) の mathlib 除く全 276 テスト（誤判定 0）。
2026-12-19、GCE `c4-standard-8`（`scripts/arena-build.sh` PGO、デフォルト設定、`leck-kernel` と 2 回交互実行の代表値）。

| データセット | 命令数 (`instructions:u`) | 時間 | 最大 RSS |
|---|---:|---:|---:|
| ALL (276 テスト) | 298.13 G (0.696×) | 16.74 s (0.537×) | 462.0 MiB (0.487×) |
| reachability | 4.85 G | 0.22 s | 81.2 MiB |
| init | 14.11 G | 0.67 s | 389.9 MiB |
| std | 25.03 G | 1.07 s | 408.6 MiB |
| con-leche | 36.15 G | 1.42 s | 434.2 MiB |
| cedar | 38.11 G | 1.62 s | 427.6 MiB |
| navier-stokes-euler | 59.39 G | 2.73 s | 416.4 MiB |
| cslib | 99.95 G | 4.74 s | 462.0 MiB |

[計測結果](https://github.com/wogikaze/AITP/actions/runs/49775765865) · [再現手順・研究記録](profiling/README.md)
