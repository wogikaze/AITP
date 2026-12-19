# 性能計測

- Arena / CI 向けビルドは `scripts/arena-build.sh`（nix、静的 glibc、Init で PGO 学習）。
- PR の CI は GCE c4-standard-8 で base/head を交互に計測。wall・命令数・最大 RSS・正誤を比較する。
- 通常の musl ビルドは開発用。異なるビルド条件の数値を直接比較しない。

## 再現

```sh
gcloud config set project PROJECT
scripts/gcp-bench.sh create --fresh
scripts/gcp-bench.sh setup
scripts/gcp-bench.sh bake
scripts/gcp-bench.sh run
```

VM は計測終了時に削除する。初回以降はイメージを再利用できる。

- 比較表: `python3 scripts/arena-table.py`
- フェーズ計測: `cargo build --release --features profile`、`AITP_PROF=table`。`AITP_PERFETTO_TRACE=<path>` を併用すると Chrome trace JSON を書き出し、`https://ui.perfetto.dev` の「Open trace file」で開ける。
- 診断: `AITP_DIAG=detailed`
- 生データ・実験パッチ: [raw/](raw/)

## 研究記録

- 2026-12-13/14: openai/math の生成は Lean の elaboration が律速。同期バッチ化は lake より遅かった。
- 2026-12-16: thin-env キャッシュ前倒しの改善は 0.3% 未満（PGO 差未分離）。関数順変更も不採用。
- 2026-12-19: 変換性の外延性優先・推移閉包・型付き検査（issue #10、`--features conv`）。判定は全モードで不変（`ext` のみ unit-like eta を受理）、命令数は +0.1〜0.2% で改善なし。コードは不採用で削除（`0c0e388` に残る）。[記録](2026-12-19-conv-strategies.md)
- 過去の詳細、出典、再現手順、旧比較表は [変更前の記録](https://github.com/wogikaze/AITP/tree/a675ed5348daf4445f885acc3642814c628f8244/profiling) を参照。
- 以前の使用方法・診断設定: [旧 README](https://github.com/wogikaze/AITP/blob/a675ed5348daf4445f885acc3642814c628f8244/README.md)
