# 公式 Arena で Corn に負ける理由の切り分け（0.1.2、未解決）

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

残る候補は、公式の CPU の世代に固有の差、入力の読み込みとメモリ回収が重なる状態、実行ごとのばらつき。公式は各 1 回で、reachability は 0.1.1 と 0.1.2 の命令数が同じでも wall が 0.16 秒と 0.31 秒だった。ただし Corn との CPU 時間の差は std・cslib・mathlib で同じ向きなので、ばらつきだけとは考えにくい。

次は c4d（AMD Turin）で両者を比べる。Intel の VM だけで Corn との勝敗を判断しない。
