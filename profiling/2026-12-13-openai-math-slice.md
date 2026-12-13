# openai/math 初計測（スライス）と JSON/susz 生成時間（2026-12-13）

`profiling/2026-12-11-baseline.md` の目標（openai/math 60 秒必達 / 30 秒最終、Mathlib 以外は NDJSON が手元に無いため未計測）に対する初計測である。スライス1件について、Lean ビルドからエクスポート・susz pack・AITP 検査までを通しで測った。全体のビルドとエクスポートは規模の見積もりに留まる（理由は後述）。

## 結論

1. **AITP 本体は律速ではない。** スライス（51,788 宣言）は susz 入力で 4.45 秒、NDJSON 入力で 5.98 秒で全件受理した。
2. **生成側が圧倒的に重い。** 内訳は Lean の elaboration（スライス107ファイルで約18分）≫ lean4export のダンプ ≒ 環境 import ≫ susz pack（0.23 秒、無視可能）。
3. **高速化フォーク `scripts/lean4export-fast` は上流とバイト一致で 1.15〜1.45×。** 残りの時間は `HashMap<Expr, _>`（キャッシュ済み32ビットハッシュ＋alpha同値比較）と環境 import が支配的で、単一スレッドのままでは桁違いの高速化は見込めない。
4. **全体（130,820 モジュール）の生成は日数規模**で、現在の単一スレッドエクスポータでは全体ベンチに届かない。次の手は (a) elaboration の並列スループット確保、(b) 並列エクスポート＋マージ、または (c) JSON を迂回する直接 susz エミッタ、のいずれかである。

## 計測条件

- 機械: WSL2、12 コア可視（nproc）、RAM 23 GiB、空きディスク 311 GB。
- 対象スライス: `OAI.Computability.DirectedFeedback.Machines.VertexLabel`。import グラフの推移的閉包は107ファイル・4.0 MB（全ファイルが `import Mathlib` している）。全体との比較用に、OAI ルート（`OAI.lean` の931 import）の閉包は130,820モジュール、全 `.lean` ファイルは163,097件。
- AITP: `target/release/aitp`（2026-12-12 ビルド）。外部 wall-clock と最大 RSS（`/usr/bin/time -f`）、各1回のみ。
- エクスポート対象定数は、環境の定数からモジュール帰属（`Environment.getModuleIdxFor?`）でスライスの107モジュールに属するものを抽出した17,093件。依存（Mathlib 等）は lean4export の通常の再帰で含まれる。

## 結果1: 生成パイプライン（スライス）

| 段階 | 時間 | CPU | 最大 RSS | 備考 |
| --- | ---: | ---: | ---: | --- |
| 依存クローン（42パッケージ）＋パッチ適用 | 数分 | — | — | lakefile の互換パッチ機構が11件に適用 |
| Mathlib キャッシュ取得 | ダウンロード8,908ファイル | — | — | `lake exe cache get`（mathlib@d13f23b7） |
| スライス107ファイルの elaboration | 約18分（wall） | 1ファイル9〜38秒 | — | 9,030 jobs 中、Mathlib 等はキャッシュヒット。`GLIBC_TUNABLES=glibc.malloc.mmap_max=0:glibc.malloc.arena_max=1` を使用（README の mmapspace 対策） |
| 環境 import のみ（定数0件で計測） | 15.6秒 | 4.7秒 | 6.85 GB | sys 10.5秒はページ faults/mmap |
| lean4export 高速版ダンプ（353 MB） | 31.3秒 | 18.0秒 | 7.93 GB | import を除くと約15.7秒、約22 MB/s |
| lean4export 上流ダンプ（353 MB） | 36.4秒 | 24.7秒 | 7.02 GB | import を除くと約20.8秒、約17 MB/s |
| susz pack（353 MB → 37 MB） | 0.23秒 | 0.44秒 | 0.23 GB | 1.5 GB/s 超（並列） |
| AITP（susz、51,788宣言） | **4.45秒** | 35.7秒 | 1.16 GB | 全件受理。約11,600宣言/秒 |
| AITP（NDJSON、51,788宣言） | 5.98秒 | 38.5秒 | 1.13 GB | 全件受理 |

宣言内訳（susz digest）: 3 axiom、14,576 def、36,279 thm、22 opaque、4 quot、904 inductive。

## 結果2: エクスポータ高速化（同一出力での比較）

`scripts/lean4export-fast` は上流 lean4export 3.1.0 のフォークで、出力はバイト一致を検証した（Init、Std、スライスの3件で `cmp` 一致）。変更点は、Json 木構築＋compress の廃止（文字列を直接構築）、`IO.println` の廃止（Stream 書き込み）、`dumpConstant` の visited チェックを `env.find?` より先に行うこと、`getUsedConstants` の跨定数メモ化である。`mdata` 剥がし（`letE` nonDep の `false` 正規化を含む）は上流のまま残した:格納済みの型は binder domain に `mdata` が付いており、これを剥がさないと構造的 dedup の対象キーが変わって出力が変わるためである（実際に剥がさない版は Nat.add の型が1ノード余分になり digest が変わった）。

| 入力 | 上流 | 高速版 | 比 |
| --- | ---: | ---: | ---: |
| Init（332 MB） | 26.7秒 / 0.97 GB | 18.4秒 / 1.85 GB | 1.45× |
| Std（548 MB） | 42.9秒 / 1.39 GB | 37.2秒 / 2.81 GB | 1.15× |
| スライス（353 MB） | 36.4秒 / 7.02 GB | 31.3秒 / 7.93 GB | 1.16× |

perf（Init、サンプリング）で高速版の自己時間は HashMap 取得約22%、`lean_dec_ref_cold` 約20%、`lean_expr_eqv` 約11%だった。上流も HashMap 取得と eqv が上位で、Json 圧縮は約6%に過ぎなかった。つまりエクスポートの床は Lean 側の `HashMap<Expr, _>` 演算と環境 import であり、この構造のままでは1.2〜1.5×が限度である（ボトムアップ hash-cons 化も試したが、共有部分木の刈り込みが無くなり177秒と逆に遅くなったため不採用。ポインタ恒等キャッシュも、ポインタハッシュが unsafe で型クラスに入れられないため不採用だった）。

## 全体への外挿（粗い見積もり）

- **elaboration**: スライスの1ファイルあたり CPU は9〜38秒（中央値約12秒）、ファイルのほとんどが `import Mathlib` するため起動コストが支配的。130,820モジュールの CPU 下限は 130,820×12秒÷12コア ≒ 36時間。スライスは依存の深さに直列化され気味でスループットは0.1ファイル/秒程度だったため、実際の wall は数日規模が見込まれる。
- **宣言数**: スライスは107ファイルで17,093定数（160件/ファイル、このスライスは密な生成ファイルが多いため上限寄りの密度）。単純外挿では全体で最大約2,100万定数、Mathlib 依存分を加えても同オーダー。
- **NDJSON/susz**: スライスは閉包込み51,788宣言で353 MB（6.8 KB/宣言）。外挿すると全体は数十〜百GB級の NDJSON になり、現在のダンプ速度（約20 MB/s）では数時間かかる。susz pack は無視できる速度のため、問題は elaboration とダンプ・import である。
- **AITP**: スライスの約11,600宣言/秒を全体に当てはめると、仮に2,100万宣言でも約30分。ただし宣言サイズの分布で大きく変わる。60秒目標には数十万宣言/秒が必要で、Mathlib の現行実測（約7,150宣言/秒、README 計測）と合わせても1〜2桁のギャップがある。

## 再現コマンド（スライス）

```sh
# 1) Mathlib キャッシュ（openai/math の lean/ ディレクトリで）
lake exe cache get
# 2) スライスのビルド
GLIBC_TUNABLES=glibc.malloc.mmap_max=0:glibc.malloc.arena_max=1 \
  lake build OAI.Computability.DirectedFeedback.Machines.VertexLabel
# 3) 定数一覧は env からモジュール帰属で抽出（ListConsts 相当の小プローブ、getModuleIdxFor? を使用）
lake env lean --run ListConsts.lean \
  OAI.Computability.DirectedFeedback.Machines.VertexLabel \
  OAI.Computability.DirectedFeedback.
# 4) エクスポートと比較
lake env lean4export-fast <module> -- $(cat consts.txt) > slice.ndjson
lake env lean4export       <module> -- $(cat consts.txt) > slice.orig.ndjson
cmp slice.ndjson slice.orig.ndjson
# 5) pack と検査
susz pack slice.ndjson slice.susz
cargo run --release -- slice.susz
```

## 保存物

- `scripts/lean4export-fast/`（高速版エクスポータ。Apache-2.0、上流 lean4export のフォーク）
- 本レポート。本計測の NDJSON（353 MB）と susz（37 MB）は `/tmp/opencode/oai-work/` に一時保存したのみで、リポジトリには含めない。
