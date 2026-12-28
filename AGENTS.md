# 開発規約

- 変更を検証後、作業用ビルド・プロファイルを除去し、コミットして origin に push する。
- README は日本語・約 2 KB を目安とする。使用方法と最新の代表値だけを記載し、計測詳細は生データと Git 履歴に残す。重複文書を作らない。

## 検証

カーネル・スケジューラ変更時は以下を実行する。警告、誤受理、受理テストの回帰は 0 件とする。

```sh
cargo test
cargo test --features profile
python3 scripts/run-arena.py target/arena --no-large --skip 'bad/perf/ite-taken-branch-bad*'
```

## 計測

- wall / 最大 RSS は `/usr/bin/time -v` で複数回計測する。
- 開発時の VM 計測・A/B 比較は `scripts/quick-bench.sh` を使い、ビルド済みバイナリを送って既存の NDJSON で回す。`scripts/gcp-bench.sh` は CI 用 VM イメージの保守（`setup`/`bake`）と最終の Arena 条件比較のみに使う。
- Arena / PR CI は `scripts/arena-build.sh`（nix rustc、ホストターゲット、Init で毎回 PGO 学習）。通常の release ビルドは musl・PGO なし。同一条件でのみ比較する。
- `AITP_PROFILE` (SIGPROF) 使用時は、必ず `RUSTFLAGS="-C force-frame-pointers=yes"` と別の `--target-dir` でビルドする。

## 実験メモ

- 性能実験の前に `profiling/` と Git 履歴で類似の実験を確認する。見送った案を再試行する場合は、前回から変わった条件や仮説を明記する。
- 採否にかかわらず、実験ごとに `profiling/` の該当メモへ追記し、なければ `YYYY-MM-DD-テーマ.md` を作る。試作コードを戻してもメモはコミットする。
- 仮説、変更点（設定値の変更前後）、入力・環境・ビルド条件、比較元と試作版の wall・最大 RSS の中央値、採否と理由、生データの参照先を簡潔に残す。ページサイズや THP を変えた場合は、対象のメモリ領域と設定も記録する。
