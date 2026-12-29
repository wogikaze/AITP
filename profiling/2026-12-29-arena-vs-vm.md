# 公式 Arena で Corn に負ける理由の切り分け（0.1.2）

[VM で Corn を抜いた版](2026-12-29-mathlib-corn-wall.md)が、公式では負けた。原因の候補を 1 つずつ再現して調べた。コードは変更していない。

公式の値（results.json、2026-12-29 00:55 UTC、各 1 回）。Corn は VM と同じ 791e034。

| データ | AITP wall / CPU | Corn wall / CPU | wall 比 | 命令数 ÷ CPU 秒（AITP / Corn） |
|---|---:|---:|---:|---:|
| init | 0.32 / 1.90 s | 0.37 / 1.99 s | 0.87 | 7.5 / 11.2 G |
| std | 0.77 / 3.98 s | 0.67 / 3.50 s | 1.15 | 6.3 / 9.9 G |
| cslib | 2.98 / 16.3 s | 2.12 / 12.8 s | 1.40 | 5.6 / 8.5 G |
| mathlib | 8.35 / 44.9 s | 5.74 / 35.7 s | 1.46 | 5.6 / 8.2 G |

命令数は AITP が少ない（mathlib 250 G 対 291 G）。負けているのは命令あたりの時間と、同時に動いたスレッド数（mathlib 5.4 対 6.2）。

公式の環境は、他の checker のログによると AMD EPYC 4.19 GHz、4 コア 8 スレッド、RAM 16 GB。orleans の開始時は空き 2.5 GB、ページキャッシュ 11.8 GB。pluplu の開始時、入力はほぼキャッシュになかった。

| 仮説 | 試したこと | 結果 |
|---|---|---|
| RAM 16 GB では一時ファイルへの書き込みが待たされる | c4-standard-8 で tmpfs を 6 GB 埋めて残り約 16 GB。入力も tmpfs。mathlib 各 2 回、musl release | AITP 7.95・7.88 → 7.91・7.91 s、Corn 7.58・7.60 → 7.58・7.56 s。dirty_ratio 20 → 80 でも 7.86 s。否定 |
| AMD 全般で遅い | Ryzen 5 5500（Zen 3、WSL2）、`taskset -c 0-7`、AITP は Arena 手順の PGO（native）、Corn は gcc 16 の PGO（x86-64-v3） | cslib（4 回）中央値 3.69 対 3.82 s、init（3 回）0.53 対 0.66 s。再現せず |
| 入力がディスクにあると遅い | 同じ Ryzen、入力だけをキャッシュから追い出す（1.7 GB/s）。cslib 各 3 回 | 中央値 4.80 対 4.90 s。再現せず |

最大 RSS の中央値（Ryzen、cslib）は AITP 368 MiB、Corn 334 MiB。

## 追記: c4d と公式の過去の成果物

`c4d-standard-8`（EPYC 9B45、4 コア 8 スレッド、L3 32 MB）。3 者ともこの VM 上で、Arena の nix 環境と各 yaml の手順でビルドした（AITP は rustc 1.99.1、Init で PGO。pluplu は a97c5d4）。入力はキャッシュ済み、交互に実行した中央値。

| データ（回数） | AITP | Corn | pluplu |
|---|---:|---:|---:|
| mathlib (3) wall | 7.03 s | 6.87 s | 4.80 s |
| mathlib 最大 RSS | 670 MiB | 680 MiB | 4,413 MiB |
| cslib (2) wall | 2.56 s | 2.54 s | 1.79 s |
| cslib (3) wall、RAM 約 16 GB | 2.51 s | 2.42 s | 1.75 s |

mathlib の全試行: AITP 7.03・7.20・6.98、Corn 6.89・6.87・6.80、pluplu 4.81・4.79・4.80 s。RAM 約 16 GB の回でも入力はキャッシュにあった。この VM のディスクは 490 MB/s で、公式の読み込み速度は再現できない。c4d では命令数を取れない。

公式の runner は 1 機種ではない。L3 は 32 MB と 96 MB の両方が報告されている。同じ checker の小テストで命令あたりの CPU 時間を回ごとに比べると、orleans は中央値の 0.76〜0.78 倍と 1.07〜1.17 倍の回に分かれ、AITP も 0.74〜0.75 倍と 1.00〜1.10 倍に分かれる。L3 の大きさとこの速さは対応しない。

- orleans の mathlib は、速い回 6.00 s（174 G 命令）、遅い回 7.52 s（178 G 命令）で 1.25 倍違う。
- AITP 0.1.2 の公式値は遅い回（1.10）。12 月 23 日の版の 8.50 s は速い回（0.74）。
- Corn は 1 回しか測られず、直接は判定できない。公式と c4d の CPU 時間の比は Corn 0.70、AITP 0.81、pluplu 0.87 なので、Corn は速い回だった可能性が高い。

AITP の 8.35 s を 1.25 で割ると約 6.7 s（推定）で、Corn の 5.74 s にはなお届かない。

結論: Corn との 1.46 倍差のうち、かなりの部分は runner の差とみられる。同じ AMD 機での実力差は約 2 %で、AITP が負ける。pluplu との 1.46 倍差は同じ機械でも残る実力差。以後の勝敗は c4d で、Arena と同じ手順でビルドし、交互に実行して判断する。
