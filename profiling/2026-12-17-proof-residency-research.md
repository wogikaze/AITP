# 証明ノードをページごとディスクへ逃がす

先に結論を書く。入力に手を加えず、先読みもせず、1 回のパースで「この式は今後参照されない」と判定する手法は、調べた範囲（Lean Kernel Arena の競合、HOL/OpenTheory、Coq、Metamath/MM0、Dedukti/Kontroli、LFSC、DRAT/LRAT/FRAT、外部記憶グラフ処理）には**一つもない**。どの系も寿命情報を、生産者の注釈、形式によるスコープ、追加パスのいずれかで手に入れている。したがって AITP が取れるのは正確な寿命ではなく、**投機的に手放し、2 回目のパースを伴わない安い手段で取り戻す**方式である。命令数の予算に最も合うのは、kefir の仕組みから事前走査を外したものだ。式ノード配列をディスク上の O_TMPFILE の MAP_PRIVATE 写像に置き、各定理の「値の範囲」を `pwrite` してから `MADV_DONTNEED` で手放す。後から参照されたページはカーネルが戻す。ID は変わらず、ユーザー空間の命令はほとんど増えない。ただし数字を並べると、NSE の目標 0.62 GB を決めているのは式ストア（20 B × 2,770 万 ≈ 0.55 GB）ではなく、**hc ヒープ（8 worker × 100 万値 × 130 B ≈ 1.04 GB）**である。式を全部消しても目標には届かない。式の解放で生まれるのは leck-kernel に対する 20% の余裕とほぼ同じ規模（推論）なので、ヒープを leck 並みに抑えることと組み合わせたときに初めて効く。命令数の余裕も **NSE で約 1.07G 命令**しかない。圧縮や ID の付け替えのような、ユーザー空間で式ごとに処理する方式は、この余裕をほぼ使い切る。arena の RSS は GNU time の `%M`、つまり子プロセスの `ru_maxrss` で、マップ中の常駐ページの最大値しか数えない。memfd、tmpfs、プロセス分割で数字だけを下げることはできるが、それは計測の抜け穴を突くだけで、メモリは減っていない。

本文での区別は次のとおり。「文書」は出典に書かれている事実、「実測」は調査メモや AITP の計測記録にある数値、「推論」は本報告の計算や解釈を指す。

## 0.62 GB を決めるのは式ストアでなく hc ヒープ

目標と現状を同じ単位に揃える。利用者から与えられた値は次のとおり。

| 項目 | NSE | mathlib |
| --- | --- | --- |
| 読み込み後 RSS | 0.69 GB | 2.07 GB |
| 既定ヒープでのピーク | 1.82 GB | 3.83 GB |
| 目標（leck-kernel の 0.8 倍） | 0.62 GB | 1.30 GB |

目標を 0.8 で割り戻すと、leck-kernel のピークは **NSE で約 0.78 GB、mathlib で約 1.63 GB** になる。これは利用者の目標値からの逆算で、arena の公開結果にある値ではない。arena の 2026-12-14 スナップショット（`results.json`）には leck-kernel が載っていない ([arena results.json](https://arena.lean-lang.org/results.json))。leck-kernel の命令数は、AITP の GCP VM（c4-standard-8、`perf_event_paranoid=2`）で 2026-12-17 に測ったもので、NSE 65.05G、mathlib 305.9G。同じ VM で AITP は 57.48G と 270.09G だった（[AITP 計測記録](../profiling/2026-12-16-nse-gap.md)）。0.9 倍の線との差は **NSE で 1.07G、mathlib で 5.2G** しかない（推論、計算）。NSE の 1.07G は AITP 全体の命令数の約 1.9% で、利用者によればパースが全体の約 10%（AITP の記録では読み込み 6.1G）を占めるので、パースの 2 割弱にあたる。

NSE の内訳を分けて計算する（推論）。

- 式ストア：20 B × 27,747,197 ≈ **0.555 GB**。読み込み後の 0.69 GB から引くと、式以外は約 0.14 GB。
- ピークの増分：1.82 − 0.69 = 1.13 GB。これは 8 worker × 100 万値 × 130 B ≈ **1.04 GB** とほぼ一致する。
- 式ノードを全部消せた場合：残るのは 0.14 + 1.04 ≈ 1.18 GB で、目標の倍近い。
- 実際に手放せる範囲：調査範囲に寿命を 1 パスで知る方法がないので、手放せるのは「1 つの定理の証明からしか届かない 72%」が上限の目安になる。宣言の型と定義本体から届く 18% は残す。これを 20 B で持つと約 0.10 GB、証明間で共有される 10% を足すと約 0.155 GB になる。

leck-kernel は式あたり約 10 B なので、式ノードに約 0.28 GB を使っている。逆算したピーク約 0.78 GB との差、約 0.5 GB がヒープなどの式以外の分である（推論）。両者を比べると、**式の解放で AITP が leck より軽くなる分（0.28 − 0.155 ≈ 0.12 GB 前後）は、必要な余裕 0.155 GB とほぼ同じ規模**になる。つまり式の解放は必要条件だが、AITP のヒープとその他が leck の約 0.5 GB を超えないことが前提になる。

ヒープを小さくする手段には、それぞれ代償がある。AITP の記録では、既定のヒープ上限を 35 万値から 100 万値に上げると NSE の命令数が 3.7% 減り、RSS は 1.1 GB から 1.8 GB に増えた（[AITP 計測記録](../profiling/2026-12-16-nse-gap.md)）。35 万値に戻すと約 2G 命令増え、1.07G の余裕を超える（推論）。一方、worker の数はほぼ命令数に影響しない。init では 8 スレッドの AITP が 21.77G / 246 MiB、4 スレッドが 21.73G / 203 MiB だった（[GCP 計測記録](../profiling/2026-12-16-gcp-bench.md)）。leck-kernel 自身も「4 つの worker が 1 つのデコード済み export を共有する」構成である ([checkers/leck-kernel.yaml](https://github.com/leanprover/lean-kernel-arena/blob/b990dc5a18de476941fbd22733678aad961aeb01/checkers/leck-kernel.yaml))。Kontroli の論文も、検査スレッドを増やすとメモリが「急激に」増え、全体は全スレッドの合計になると報告している ([Färber, arXiv 2102.08766](https://arxiv.org/pdf/2102.08766))。

mathlib では式ストアが主役になる。Susz の README によると Mathlib の式は 1 億 500 万個で ([Susz README](https://github.com/jasisz/susz/blob/cc361832fa8da16bc82cb0c8c3130ca55adc5d3d/README.md))、20 B なら約 2.1 GB になり、読み込み後の 2.07 GB とほぼ一致する。ただし AITP の mathlib export と同じ版かは確認していない。NSE と同じく 72% を手放せるなら、式の常駐は 0.4〜0.6 GB に下がる。とはいえ mathlib での 18%/72% という比率は測っていない（推論）。

### 競合の数値（arena の 2026-12-14 スナップショット、arena の計測機）

| checker | mathlib RSS / 命令数 | NSE RSS / 命令数 | 証明の扱い |
| --- | --- | --- | --- |
| kefir | 1110 MiB / 1490G | 427 MiB / 336G | 逆向きの事前走査、ID の付け替え、一時ファイルへ退避 |
| rpylean | 1387 MiB / 452G | 469 MiB / 106G | 参照数の事前走査と 2 枚のスラブ |
| gruszka | 1881 MiB / 425G | 627 MiB / 114G | `susz pack` でバイナリ化し、ブロックを必要時にデコード |
| con-ron-stream | 3485 MiB / 3490G | 1030 MiB / 1161G | 16 B のディスク記録を 1 回書き、証明を遅延実体化 |
| official | 10152 MiB / 12097G | 2551 MiB / 4031G | 全部保持 |

出典は [arena results.json](https://arena.lean-lang.org/results.json)（2026-12-14 に取得）。この表の命令数は arena の計測機のもので、上の leck-kernel と AITP の数値は AITP の GCP VM のものなので、機械が違う。この点を踏まえても、**RSS が低い競合はどれも事前のパスを払っていて、命令数は leck-kernel（約 65G）の 1.6 倍以上**ある（推論。機械が違うので比は目安）。NSE は 27.7M 式で、rpylean の圧縮が有効になる閾値 32M ノードを下回る。そのため rpylean の 469 MiB は、12 B/ノードで全部保持した値だと考えられる（推論）。

## 寿命情報は必ず誰かが先に払っている

この問題が難しいのは、lean4export の出力形式のためである。lean4export は名前・レベル・式をファイル全体で重複排除し、その表を途中でリセットしない。定理ごとに、まだ出していない型の式、値の式、`thm` 行の順に書き出す。証明を省くオプションはない ([core LeanExport/Basic.lean](https://github.com/leanprover/lean4/blob/9afc056e21744a3cefba1dc459201b4f3e881c72/src/LeanExport/Basic.lean#L255-L283))。ある証明で初めて出た部分項を、後の宣言は型の中からでも ID で参照できる。だから「証明専用」かどうかは EOF まで決まらない。

他の系では、寿命情報は次の 3 つのどれかから来ている。

**1. 生産者が注釈する。**
- OpenTheory の `remove` は「`ref` と同じだが、辞書の項目も消す」命令である ([OpenTheory Article Format](http://www.gilith.com/opentheory/article.html))。
- Isabelle の HOL Light インポータは負の添字を最後の使用とみなし、読んだ直後に `Inttab.delete` する ([import_rule.ML](https://isabelle.in.tum.de/repos/isabelle/raw-file/tip/src/HOL/Import/import_rule.ML))。
- DRAT の削除行は、検査コストを下げるために追加された ([DRAT format, arXiv 1610.06229](https://arxiv.org/pdf/1610.06229))。
- FRAT は削除と final 行に加えて、ディスク上を逆向きに読む処理を使う。メモリのピークは中央値で DRAT ツールチェーンの **5.4%**、平均で 318.62 MB 対 2659.07 MB だった。ヒントを外しても、メモリの削減は「ほぼ変わらなかった」 ([FRAT, arXiv 2109.09665](https://arxiv.org/html/2109.09665v3))。

**2. 形式がスコープを区切る。**
- Metamath の圧縮証明の `Z` ヒープは、証明ごとの局所的なものである ([mmverify.py](https://raw.githubusercontent.com/david-a-wheeler/mmverify.py/master/mmverify.py))。
- MM0 の store は「証明ごとに消される書き込み一度きりのアリーナ」で、set.mm 全体でもメモリの最高水位は **1 MB 未満**だった ([Carneiro, arXiv 1910.10703](https://arxiv.org/pdf/1910.10703))。
- Dedukti は不透明定義の本体を検査し、型だけをシグネチャに追加する ([Dedukti api/env.ml](https://raw.githubusercontent.com/Deducteam/Dedukti/master/api/env.ml))。
- Coq は不透明な証明を `.vo` の別セグメントに置き、オフセットとダイジェストで遅延読み込みする ([Coq vernac/library.ml](https://raw.githubusercontent.com/coq/coq/V8.15.1/vernac/library.ml))。

**3. 追加のパスで計算する。**
- Kaliszyk–Krauss のオフライン GC は「大量のメモリを使う」と明記されている ([offline.ml](https://isabelle.in.tum.de/repos/isabelle/raw-file/tip/src/HOL/Import/offline/offline.ml))。
- hol2dk は `use` と `purge` で最終使用の配列を作る ([hol2dk README](https://github.com/Deducteam/hol2dk))。
- drat-trim の逆向き検査では、逆向きで最初に印が付いた時点が、順向きでの最後の使用になる ([DRAT-trim, SAT 2014](https://www.cs.utexas.edu/~marijn/publications/drat-trim.pdf))。

Lean の arena の競合も、この 3 番目の型に入る。

- **kefir** は 8 MiB 単位の `pread` で NDJSON を後ろから読み、各行を「証明」か「恒久」かに分類する。「定理の値の根は証明を、他の宣言の根は恒久を与える」という規則による。結果は「ヒントであって入力検証の結果ではない」とされ、本パスで矛盾が見つかるとストリーミングモードでやり直す ([kefir prescan.rs](https://github.com/dmitrykorolev/kefir/blob/4ed5a3b187795e477946d9327dc31096c65041c3/src/decode/prescan.rs#L1-L45)、[renumber.rs](https://github.com/dmitrykorolev/kefir/blob/4ed5a3b187795e477946d9327dc31096c65041c3/src/syntax/expressions/renumber.rs#L1-L20))。
- **rpylean** は式ごとに 1 バイトの飽和参照数を事前走査で数える ([rpylean parser.py](https://github.com/Julian/rpylean/blob/0548b56ba682f142dbec2166ec143257757dffed/rpylean/parser.py#L197-L290))。
- **Susz** は 1 回の読み込みで式ごとに 13 B（種別 1 B、子 4 B × 2、所有者 4 B）を全部保持し、所有者をまとめてから配置を決める。Mathlib では 34.0G 命令、最大 RSS 2053 MB かかる ([Susz README](https://github.com/jasisz/susz/blob/cc361832fa8da16bc82cb0c8c3130ca55adc5d3d/README.md))。
- **con-ron-stream** は NDJSON を 1 回だけパースし、式ごとに 16 B の `DiskExpr` を書く。それを `mmap` して、証明を定理ごとに実体化する。61.57 GB の RH/GRH export を 6.72 GiB で検査した（素の con-ron は 44.56 GiB）([CON-RON-STREAM.md](https://github.com/liaoliaojun/con-ron/blob/92e8450df937bbdbe45a629a2e69dbfb6e7e977c/CON-RON-STREAM.md))。

調査メモの結論もこれと一致する。**大域的にハッシュコンシングされた証明 DAG について、生産者の協力なしに 1 パスで最終使用を求める手法は、文献にない**。

それでも投機的に手放すことが健全でいられるのは、Lean 側の性質による。C++ カーネルの `has_value()` は定義に対してだけ真になり、ソースには定理は「不透明な宣言と同じように扱う」とある。`is_delta` が使うのもこの既定値なので、**カーネルは定理を δ 展開しない** ([lean4 declaration.h](https://github.com/leanprover/lean4/blob/9afc056e21744a3cefba1dc459201b4f3e881c72/src/kernel/declaration.h#L470-L476)、[type_checker.cpp](https://github.com/leanprover/lean4/blob/9afc056e21744a3cefba1dc459201b4f3e881c72/src/kernel/type_checker.cpp#L566-L576))。定理の値が必要になるのは、その定理を検査するときだけである。後で必要になりうるのは値そのものではなく、値が導入した共有ノードで、これは exporter の重複排除が生んだ副作用にすぎない。SAT の系でも、削除を誤ったときに起きるのは検査の失敗で、偽の受理にはならない ([DRAT format](https://arxiv.org/pdf/1610.06229))。同じように AITP でも、手放したノードを同じバイト列で取り戻すか、取り戻せなければ異常終了するなら、偽の受理は起こらない（推論）。

## 固定入力で使える手法と費用：余裕は約 1G 命令

使える手法と使えない手法を一つの表にまとめる。「2 回目」は NDJSON テキストの 2 回目のパースを、「全体常駐」は入力全体を展開した形で保持することを指す。命令数の数字は、特記がない限り推論による概算である。

| 手法 | 仕組み | 使用例 | 2 回目 | 全体常駐 | 命令数 | メモリ | 健全性 | 固定入力での適用 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| A. ID を保つ領域の退避（事前走査なし） | ノード配列をディスク上の一時ファイルの MAP_PRIVATE 写像に置く。定理の値の範囲を `pwrite` してから `MADV_DONTNEED`。再参照はページフォールトで戻る | kefir の領域機構（事前走査と付け替えつきで使用）([region.rs](https://github.com/dmitrykorolev/kefir/blob/4ed5a3b187795e477946d9327dc31096c65041c3/src/syntax/expressions/nodes/region.rs#L1-L35)) | なし | なし | ユーザー空間はほぼ 0。カーネル側（`pwrite` の複写とフォールト）は paranoid=2 なら数えられない | 常駐は残す 18% と再フォールトしたページ。ページ単位（4 KiB = 16 B ノード 256 個）なので、共有ノードが散らばると膨らむ | 同じバイト列が戻るので意味は変わらない。ENOSPC は SIGBUS になる（kefir は `posix_fallocate` で予約）。偽の受理はない | 可能。exporter の順序（型ノード、値ノード、`thm`）から、値の範囲は（型の根、値の根］とわかる |
| B. メモリ内の圧縮した冷層と、参照時の昇格 | 証明を検査し終えたノードを、自分からの距離の varint 符号で圧縮した塊に移す。後で参照されたら復元し、生きているスラブへ昇格させ、転送表を引く | rpylean の 2 枚のスラブと昇格（参照数つき）、Git pack、WebGraph、MM0 の「検証済みの圧縮形を読み直す」 | なし | なし（圧縮形で全体が残る） | 符号化 82% × 2,770 万 × 20〜40 命令 ≈ 0.45〜0.9G。転送表の確認が参照ごとにかかる | NSE の App は LEB128 で **4.12 B**、zlib-1 で 2.76 B（実測） | 復元が完全なら安全。ポインタをキーにしたキャッシュは、昇格のたびに無効化が要る | 可能。ただし命令数の余裕をほぼ使い切る。検査をパースと並行して進めないと、全証明を 1 回ずつ復元する分も加わる |
| C. 一時ファイルを `pread` でブロック単位に読む | 圧縮記録を O_TMPFILE に書き、ページキャッシュから `pread` する | frat-rs の一時ファイル、con-ron-stream | なし | なし | `pread` は 1 回 0.76 µs（実測、WSL2）。ノードごとに読むと 2,770 万回で約 21 秒になり、論外 | ページキャッシュは `ru_maxrss` に入らない | B と同じ | 証明やブロック単位でまとめて読むなら可能。ただしアクセスのたびに常駐しているかの確認が要り、命令数が増える |
| D. ノードを小さくする | 20 B を 16 B（kefir）や 12 B（rpylean）にする | kefir、rpylean、Susz（13 B） | なし | 全体常駐のまま | メタ情報を遅延計算すれば、その分増える | NSE で 0.11〜0.22 GB 減 | 影響なし | 可能。ただし単独では mathlib の目標に届かない |
| E. 定理ごとの作業状態の消去 | 証明の検査が終わったら、推論キャッシュやヒープをまとめて捨てる | Dedukti、MM0 の store リセット、Kontroli | なし | なし | ヒープを縮めると再利用が減る（35 万値なら NSE で +3.7%）（実測） | worker 数 × ヒープ上限で決まる | キャッシュのキーが ID なら安全 | 可能。ここが最大の項目 |
| ✗ 事前走査（逆向きの分類、参照数） | テキストからもう一度、子の ID だけを抜き出す | kefir、rpylean | あり（軽量） | なし | 費用は文書化されていない。2,770 万行 × 約 30 命令なら 0.8G 前後（推論）で、余裕の 1.07G に迫る | 1 行あたり 1 ビットから 1 バイト | ヒントとして本パスで検証すれば安全 | 制約違反。余裕を測ったうえでの例外としてしか使えない |
| ✗ Susz のような変換 | 全体を 13 B/式で保持して所有者を決め、ブロックに並べ替える | gruszka、pestka | 変換が 1 回目のパースを置き換える | あり（13 B/式） | Mathlib で pack 34.0G、デコード 13.6G（文書） | pack の最大 RSS 2053 MB（文書） | 安全 | 命令数で不可能 |
| ✗ 最終使用の注釈、逆向きの刈り込み | 生産者の削除情報を使う。あるいは全部を読み込んで逆向きに印を付ける | OpenTheory、DRAT、FRAT、drat-trim | 入力の変更か全読み込みが要る | あり | — | — | 刈り込みでは使われない手順を検査しない | 入力が固定なので使えない。カーネルは全宣言を検査する必要がある |

### A：ID を保ったまま退避する

kefir の README は、入力をストリームで流し、宣言ごとに作業用の記憶を解放し、デコードした式は「1 行 16 B の行として最後まで保持する」と説明している ([kefir README](https://github.com/dmitrykorolev/kefir/blob/4ed5a3b187795e477946d9327dc31096c65041c3/README.md))。解放の部分は region.rs に書かれている。

- すべての行を 1 つの `mmap` 予約に置く。解放を有効にすると、それは無名の `O_TMPFILE` を MAP_PRIVATE で写したものになる。
- 証明の範囲は `posix_fallocate` しておく。
- 証明のページを解放するときは、そのバイト列を同じオフセットに `pwrite` で書き、私的な複製を `MADV_DONTNEED` で捨てる。次にアクセスすると、Linux はファイルからそのページを供給する ([kefir region.rs](https://github.com/dmitrykorolev/kefir/blob/4ed5a3b187795e477946d9327dc31096c65041c3/src/syntax/expressions/nodes/region.rs#L1-L35))。

kefir はこれを、640 MiB 以上の通常ファイルに対して事前走査と ID の付け替えを組み合わせて使う ([kefir run.rs](https://github.com/dmitrykorolev/kefir/blob/4ed5a3b187795e477946d9327dc31096c65041c3/src/run.rs#L216-L229))。AITP に持ち込むときの要点は、事前走査がなくても解放の機構は成り立つことである（推論）。

- 退避の単位：exporter はある定理の新しい型ノードを先に、値ノードをその後に書く。だから `thm` 行が来た時点で（型の根の ID、値の根の ID］が「この定理の値が初めて導入したノード」の範囲になる。
- 退避の時期：
  - 読み込みと検査を並行させる場合は、全 worker がその定理を通過した時点で手放す。
  - 現在の「全部読んでから検査する」構造のままなら、読み込みの時点で手放し、検査の時点でページフォールトで戻せばよい。この方式なら、スケジューラを書き直さずに済む。
- 費用：戻すときのフォールトはカーネルで処理されるので、ユーザー空間の命令数には加わらない。NSE で手放す量は、72% の約 0.4 GB、ページにして約 10 万枚になる（推論、計算）。
- 実装上の制約：AITP の初期ノード配列は、`MADV_HUGEPAGE` を付けた無名の slab である（`src/arena/interner.rs`）。2 MiB の巨大ページでは 4 KiB 単位の解放と相性が悪いので、この領域はファイル写像の 4 KiB ページにする必要がある。TLB ミスが増えて経過時間が延びる可能性はあるが、命令数には効かない（推論）。

この方式の最大の不確実性は、ページの粒度にある。調査メモの実測では、NSE の App の子への参照のうち 35.2% が 16,383 ID より遠くを指していた。ただしその参照先は **1,052,188 個（全ノードの 3.8%）**に集中し、70% は先頭の 2^21 ID（前置部分）に向かっていた。前置部分は恒久側なので問題にならない。問題は、値の範囲の中にある「後で参照されるノード」がページにどう散らばるかで、これは**まだ測っていない**。kefir は付け替えで恒久の行と証明の行を分けているので、この問題を避けられる。AITP は付け替えをしないので、再フォールトしたページがそのまま常駐する。対策は、古い値の範囲を定期的にもう一度手放すことである。

### B：メモリ内の圧縮冷層

rpylean の 2 枚のスラブ方式では、作業用スラブを捨てる直前に、参照数が 0 でないノードを生きているスラブへ昇格させ、転送表に記録する ([rpylean _dag_scratch.py](https://github.com/Julian/rpylean/blob/0548b56ba682f142dbec2166ec143257757dffed/rpylean/_objects/_dag_scratch.py#L335-L385))。参照数がない AITP では、昇格させるかどうかを後からの参照で決めるしかない。そのため捨てたノードの退避先が必要になり、それが圧縮した冷層になる。

符号化には、FRAT や binary DRAT の varint と、Git pack の負のオフセットが参考になる ([gitformat-pack](https://git-scm.com/docs/gitformat-pack))。圧縮率は良い。

- LEB128 で App あたり 4.12 B（実測）。
- 遠い参照を人気の参照先の表で引けば、約 3.5 B（推論）。
- Stream VByte のような SIMD デコードは、1 秒に 40 億整数以上を処理する ([Stream VByte, arXiv 1709.08990](https://arxiv.org/abs/1709.08990v2))。

弱点は命令数である。82% のノードを 1 回ずつ符号化するだけで、余裕の 1.07G の半分から全部を使う（推論）。さらに、全部読んでから検査する構造のままだと、各証明を検査時に復元する分も加わり、余裕を超える。B を使うなら、読み込みと検査を並行させる設計が前提になる。

B の利点は計測方法に左右されないことである。cgroup のメモリ計測やディスクのない環境でも、同じだけ RSS が減る。MM0 の論文にある「最初の読み込みで検証したものを、後で安全に読み直せる」という論点は、B にも A にもそのまま当てはまる ([arXiv 1910.10703](https://arxiv.org/pdf/1910.10703))。冷層は AITP 自身が書いた変更不能なバッファなので、Coq のようなダイジェストの再確認はいらない（推論）。

## arena の RSS はマップ中の常駐ページの最大値

**計測の仕組み（文書）。** arena は各実行を `perf stat -e task-clock -e instructions -- time -f "...max_rss_kb=%M" -- <cmd>` で包み、`max_rss = max_rss_kb * 1024` を記録する ([lka.py](https://github.com/leanprover/lean-kernel-arena/blob/b990dc5a18de476941fbd22733678aad961aeb01/lka.py#L487-L590))。GNU time の `%M` は getrusage の値そのもので ([GNU time manual](https://www.gnu.org/software/time/manual/time.html))、子プロセスについては「プロセスツリーの合計ではなく、最大の子の RSS」になる ([getrusage(2)](https://man7.org/linux/man-pages/man2/getrusage.2.html))。カーネルでは、`get_mm_rss` が MM_FILEPAGES、MM_ANONPAGES、MM_SHMEMPAGES の和で、スワップ項目は含まない。`hiwater_rss` は、RSS が下がる直前（DONTNEED、munmap、回収、移動）にだけ更新される ([include/linux/mm.h](https://git.kernel.org/pub/scm/linux/kernel/git/torvalds/linux.git/tree/include/linux/mm.h)、[mm/rmap.c](https://git.kernel.org/pub/scm/linux/kernel/git/torvalds/linux.git/tree/mm/rmap.c))。

**何が数えられ、何が数えられないか。** 調査メモの実測（WSL2、Linux 6.18、512 MiB）では次のようになった。

| 状況 | 子の `ru_maxrss` |
| --- | --- |
| `read`/`pread` で読んだファイル（ページキャッシュ） | 1.8 MiB（数えられない） |
| `mmap` して全部触ったファイル | 513 MiB |
| 32 MiB ごとに `MADV_DONTNEED` したファイル写像 | 32 MiB |
| `write` で埋めたがマップしていない memfd | 1.8 MiB（RAM は 512 MiB 使われている） |
| 無名メモリに `MADV_FREE` | 513 MiB |
| 無名メモリに `MADV_COLD` | 513 MiB |
| 無名メモリに `MADV_PAGEOUT`（スワップあり） | 32 MiB（スワップは数えられない） |

`MADV_DONTNEED` は「呼び出したプロセスの RSS を直ちに減らす」が、`MADV_FREE` はメモリが逼迫するまで解放を遅らせうる ([madvise(2)](https://man7.org/linux/man-pages/man2/madvise.2.html))。Go 1.16 が既定を DONTNEED に戻したのも、RSS を実際の使用量に近づけるためだった ([Go 1.16 release notes](https://go.dev/doc/go1.16))。

AITP 側の確認事項は次のとおり。

- 入力は `mmap` と `MADV_SEQUENTIAL` で読み、読み終えた範囲を DONTNEED している（`src/reader/loader.rs`）。そのため入力テキストが RssFile に溜まる問題は、すでに対処済みと考えられる。
- 最高水位なので、解放はピークができる前に済ませる必要がある。
- アロケータが解放したメモリを MADV_FREE でしか返さないと、RSS は下がらない（推論）。

**命令数の数え方。** perf の `instructions` は子プロセスを含めて数える。CI のコメントには「paranoid=2 ではユーザー空間だけ」とあるが、CI の手順は paranoid を −1 にしようとも試みる ([build-and-deploy.yml](https://github.com/leanprover/lean-kernel-arena/blob/b990dc5a18de476941fbd22733678aad961aeb01/.github/workflows/build-and-deploy.yml#L84-L160))。mathlib と NSE は `skip-on-ci: true` で、どの機械で測っているかは確認できていない ([tests/navier-stokes-euler.yaml](https://github.com/leanprover/lean-kernel-arena/blob/b990dc5a18de476941fbd22733678aad961aeb01/tests/navier-stokes-euler.yaml))。A がユーザー空間の命令を増やさないという利点は、この「ユーザー空間だけ」という前提に依存する。カーネル命令まで数える機械では、約 10 万回のフォールトと約 0.4 GB の `pwrite` の分が加わる。フォールト 1 回が数千命令なら 0.2〜0.5G 程度で、それでも余裕の中に収まる見込みである（推論）。

**計測の抜け穴について。** 次の操作は、物理メモリを減らさずに `%M` だけを下げる。

- データをマップしない memfd や tmpfs に置き、`pread` で読む。
- 同時に動く複数プロセスに分ける（最大値しか数えられないため）。
- `MADV_PAGEOUT` でスワップへ追い出す。ただし GCP のイメージには通常スワップがないので、効かないと考えられる（推論）。

cgroup v2 の `memory.peak` は、ページキャッシュ、tmpfs/shmem、zswap まで数える ([cgroup-v2.rst](https://docs.kernel.org/admin-guide/cgroup-v2.html))。arena が計測方法を cgroup に変えれば、これらの抜け穴はすぐに消える。ディスク上の一時ファイルに書いて DONTNEED する方式（A）は、書き戻しが終わればページがクリーンになり回収可能になるので、実際の削減と言える。kefir（O_TMPFILE）と gruszka（TMPDIR の `.susz`）はどちらもこの形で、arena に受け入れられている ([checkers/gruszka.yaml](https://github.com/leanprover/lean-kernel-arena/blob/b990dc5a18de476941fbd22733678aad961aeb01/checkers/gruszka.yaml))。なお gruszka の「pack してから検査する」は順番に動く 2 つのプロセスなので、測られるのは両者の最大値であり、抜け穴ではない。

ただし、一時ファイルの置き場所が tmpfs だと、A も実質的に memfd と同じになる。置き場所のファイルシステムを `statfs` で確認し、tmpfs なら B に切り替えるのが誠実な実装である（推論）。arena のどの規則にも、メモリに関する工夫を制限する記述は見つからなかった。

## AITP への推奨順位

**1 位：hc ヒープを leck 並みに抑える。** 証明式とは別の課題だが、最初に手を付けるべきである。NSE では、式を全部消してもヒープだけで 1.04 GB 残る。順番は次のとおり。

- worker を 8 から 4 にする。命令数はほとんど変わらず（init の実測）、ヒープは半分になる。
- 値あたり 130 B を詰める。
- 定理ごとの作業状態を消去する（E）。

ヒープ上限を下げると命令数が増える（35 万値で +3.7%）ので、値の数ではなく、worker 数と値の大きさを先に削る。

**2 位：書く前に分布を測る。** NSE の各定理について（型の根、値の根］を求め、それより後の行が参照する ID を数える。調べるのは次の 3 つで、既存の Python 1 パスのスクリプト（appdelta.py と同じ形）で 1 回測れる。

- 何ページ（16 B のノードなら 256 個、4 B のメタなら 1024 個で 1 ページ）に散らばるか。
- それがファイル上の位置とともにどう積み上がるか。
- 値の範囲の外にあって、後で再利用される証明ノードがどれだけあるか。

再フォールトするページが数万枚（数百 MB 未満）に収まれば、A だけで足りる。これを超えるなら、B か、定期的な再解放が必要になる。

**3 位：A（ID を保つ領域の退避、事前走査なし）を実装する。** 推奨の本命である。理由は 4 つある。

- 2 回目のパースがない。
- ID を変えないので、ハッシュ表やキャッシュのキーがそのまま使え、ABA 型の不健全性が生じない。
- ユーザー空間の命令がほぼ増えず、1.07G の余裕を消費しない。
- 現在の「全部読んでから検査する」構造のままでも入れられる。

必要な工夫は次のとおり。

- 一時ファイルを `posix_fallocate` で予約し、SIGBUS を防ぐ。
- `pwrite` が失敗したら判定を保留して止まる（偽の受理は起こりえない）。
- ノード配列の巨大ページをやめる。
- 置き場所が tmpfs なら使わない。

**4 位：B（圧縮した冷層と参照時の昇格）を予備として用意する。** A のページ粒度が悪いとき、あるいは置き場所がメモリ上しかないときに使う。読み込みと検査を並行させることが前提で、符号化の費用（推論で 0.45〜0.9G）が NSE の余裕にほぼ等しいので、他の命令数削減と組み合わせる必要がある。

**5 位：D（ノードを 20 B から 16 B へ）を補助に使う。** NSE で約 0.11 GB 減る。A と組み合わせれば、恒久側の 18% にも効く。

**採らない手法。** kefir や rpylean 型の事前走査は利用者の制約に反する。費用も文書化されておらず、概算で余裕の大半を使う。Susz 型の変換は Mathlib で 34G + 13.6G 命令かかる。最終使用の注釈と逆向きの刈り込みは、入力の変更か全体の読み込みが必要で、刈り込みは使われない手順を検査しない。memfd や tmpfs、同時に動くプロセスへの分割は計測の抜け穴を突くだけである。`MADV_FREE` と `MADV_COLD` は RSS を下げない。

## 結論

調査でわかったのは、AITP の課題が「寿命を当てる」ことではなく、「外れたときの費用をどこに付けるか」だということである。寿命を 1 パスで当てる方法は、どの分野にもなかった。一方、外れの費用をユーザー空間の命令ではなく、カーネルのページフォールトとページキャッシュに付ける方法は、kefir がすでに arena で実用にしている。そして arena の計測（ユーザー空間の命令、マップ中の常駐ページ）は、まさにその二つを数えない。これは抜け穴ではない。ディスクへ書いてページを手放すのは本物の削減であり、tmpfs や memfd との違いは、計測方法が cgroup に変わっても成り立つかどうかで判定できる。

もう一つの発見は、目標の配分である。leck-kernel の約 0.78 GB のうち式ノードは約 0.28 GB で、証明式を手放して AITP が得られる差は、必要な 20% の余裕とほぼ同じ大きさにしかならない（推論）。証明式の退避は決め手ではあるが、hc ヒープと worker 数を leck と同じ水準に揃えて初めて、目標の数字に変わる。次の具体的な一歩は、値の範囲への後からの参照がページにどう散らばるかを、NSE で 1 回測ることである。その結果で、A だけで足りるか、B の命令費用を払う必要があるかが決まる。
