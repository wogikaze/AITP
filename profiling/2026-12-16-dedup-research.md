# 重複計算を減らす先行技術の調査と thin-env キャッシュの A/B（2026-12-16）

計測したのは `ee36338` である。
本書と `raw/2026-12-16-dedup/` は実験成果物で、本番コードは変更していない。
本書の作成時点の最新 main は `a262ccd`（NDJSON reader・arena interner・`kernel/mod.rs` の変更と PGO プロファイルの更新を含む）で、**最新の reader では計測していない**。
trial パッチが触る `src/kernel/nbe.rs` と、計数器パッチが触る `src/profiler.rs` は、`ee36338` と `a262ccd` で同一である。
ただし reader と arena の変更、および PGO プロファイルの違いが命令数に与える影響は未確認である。

## 結論

1. **候補は3件に絞った。2件は AITP に部分的に対応する仕組みがあるが、先行技術と同じものではない。**
   - Courant–Leroy の conv プロセス共有は、実行中のプロセスを共有し、両方の展開枝を公平に交互実行する。
     AITP の対応物は、完了した対の結果を保存する ConvCache と、予算付きの逐次的な局所 probe であり、仕組みが違う。
   - Grégoire–Leroy の強簡約は、開いた項を含む汎用の強簡約・変換判定をコンパイルする。
     AITP の `fast_eval` は、閉じた項に限った特殊化経路である。
   - 3件目の「閉包環境の射影結果の再利用」は先行技術から直接取ったものではない。AITP の既存コードに基づく独自の仮説で、これを A/B した。
2. **trial（thin-env キャッシュの前倒し）は、命令数をわずかに減らした。効果は 0.3% 未満で、パッチ単独の効果とも断定できない。**
   - 命令数の変化は mathlib −0.265%、std −0.141%、init −0.087%、cedar −0.019% だった。
   - mathlib と std は、base と trial の値域が重ならない。init と cedar は値域が重なる。
   - base と trial は PGO を別々に学習しているので、この差には PGO 学習の違いが混ざりうる（後述）。
   - RSS の変化は ±0.3% 以内だった。
   - 正しさは、試験した範囲では保たれた。全入力で出力が同一で、arena の誤受理と回帰はともに 0 件だった。
3. **計数器で見ると、trial が新たに減らせる射影は多くない。**
   - std では `v_thin_env` 呼び出し 2,139万回のうち、trial でキャッシュに当たった ≤2変数の射影は 237万回だった。
   - これは「trial で新規に効いた分」の上限であって、実数ではない。base も ≤2変数の一部をキャッシュで処理しているためである。
   - 1回あたりの節約命令数は測っていない。見積もりが実測と同じ桁になるのは整合確認にすぎず、偶然の一致を排除できない。
4. **大きな重複が残っているかどうかは、今回見た範囲でしか言えない。**
   - 測ったのは thin-env 射影、変換キャッシュの hit/miss、展開回数の計数と、トップレベル span である。
   - この範囲では、thin-env 射影に 10倍規模の重複は見えなかった。
   - 型推論、whnf、各 memo の重複率や、span より細かい内訳は測っていない。ほかに大きな重複がないとは言えない。
5. **POPL の `perfect` 事例（arena `repeated-subproblem`）では、AITP の命令数は n=320 まで n に比例して増えた。**
   - n=640 では命令数が約10倍に跳ね、その分は投機的な反証 `fast_eval_disprove` の1回の試行に集中していた。
   - コードで確認すると、この反証の比較は対の memo を持たない。
   - 対を memo すれば線形に戻る見込みはあるが、効果は未検証である。
   - std/cedar/init では同 span が 0.02% 以下だった。

**推奨: thin-cache-first パッチは本番に入れない。**
効果が小さく、PGO の学習差と切り分けられていないうえ、最新 reader（`a262ccd`）では測っていないためである。
採る場合は、`a262ccd` 以降のベースで、コミット済みのプロファイルを更新したうえで再計測してから判断する。

## 出典と確認したコード

| 対象 | 出典 | 確認したコード（固定 rev） |
|---|---|---|
| Courant & Leroy | *A Lazy, Concurrent Convertibility Checker*, Proc. ACM Program. Lang. 10 (POPL), Article 53, 2026. DOI [10.1145/3776695](https://doi.org/10.1145/3776695), [arXiv:2510.18418v2](https://arxiv.org/abs/2510.18418v2)。§6.1, §6.3, §6.4, §10 を読んだ | [efficient-convertibility `5530c38` ml/convert_ext.ml](https://github.com/Ekdohibs/efficient-convertibility/blob/5530c38fc2aa5b63bb63eb4efa9f39014309cff0/ml/convert_ext.ml)。`cthreads_memo` と `mkcthread`（L354, L396–L401）、`CAnd`/`CPar`/`CParOr`（L69–L71） |
| Grégoire & Leroy | *A Compiled Implementation of Strong Reduction*, ICFP '02, pp. 235–246. DOI [10.1145/581478.581501](https://doi.org/10.1145/581478.581501)（Crossref で確認）。図5/図6 を読んだ | Rocq [`V8.20.0`（`e802567`）](https://github.com/rocq-prover/rocq/tree/e802567167ed245d3a6d6f9ab42f15ff3d574f4c) の [kernel/vconv.ml](https://github.com/rocq-prover/rocq/blob/e802567167ed245d3a6d6f9ab42f15ff3d574f4c/kernel/vconv.ml)、[kernel/vmbytegen.ml](https://github.com/rocq-prover/rocq/blob/e802567167ed245d3a6d6f9ab42f15ff3d574f4c/kernel/vmbytegen.ml)、[kernel/byterun/coq_interp.c](https://github.com/rocq-prover/rocq/blob/e802567167ed245d3a6d6f9ab42f15ff3d574f4c/kernel/byterun/coq_interp.c)。手元の3ファイルの blob hash が V8.20.0/V8.20.1 と一致した。vmbytegen.ml は 9.x と異なるので、**最新の Rocq ではない** |
| MM0 | Carneiro, *Metamath Zero: The Cartesian Theorem Prover*, [arXiv:1910.10703v3](https://arxiv.org/abs/1910.10703v3) | [mm0 `d2ba6e7` mm0-c/verifier.c](https://github.com/digama0/mm0/blob/d2ba6e7d019bdd6134dd89b477becb7fc6e71e43/mm0-c/verifier.c)。`CMD_PROOF_REF`（ConvRef、L377–L393）、`CONV`/`REFL`/`SYMM`/`CONG`/`UNFOLD`/`CONV_CUT`/`CONV_SAVE`（L537–L617） |
| kontroli-rs | Färber, *Terms for Efficient Proof Checking and Parsing*, CPP 2023. DOI [10.1145/3573105.3575686](https://doi.org/10.1145/3573105.3575686)（書誌は OpenAlex で確認。本文は読んでいない） | [kontroli-rs `22bfbdf` kontroli/src/kernel/reduce.rs L230–L241](https://github.com/01mf02/kontroli-rs/blob/22bfbdfc6d20502589c4c53369cf76ebcb1b8178/kontroli/src/kernel/reduce.rs#L230-L241) |
| smalltt | 論文なし（README の glued evaluation の節） | [smalltt `ea99b0f` src/CoreTypes.hs L28–L34](https://github.com/AndrasKovacs/smalltt/blob/ea99b0f478e50dcb81ea19e40bfb4262339b22aa/src/CoreTypes.hs#L28-L34)、[src/Evaluation.hs L87](https://github.com/AndrasKovacs/smalltt/blob/ea99b0f478e50dcb81ea19e40bfb4262339b22aa/src/Evaluation.hs#L87) |

AITP 側の参照はすべて `ee36338` の行番号で、`src/kernel/nbe.rs` を省略した場合は nbe.rs を指す。

- 変換キャッシュと変換本体: `ConvCache` L1464、`v_conv` L7110、`v_conv_uncached` L7498、`v_same` L8180
- 同じ頭の引数比較: `v_args_eq_const` L7942、`v_probe_suffix` L8072（128 step 上限は L8094）
- 展開の memo: `v_unfold` L5448
- 投機的な反証: `v_race_disprove` L7267、`v_race_tick` L7293、`DISPROVE_RATIO` L1984、4,000 step の閾値 L7647、`v_step` からの tick L4127
- thin-env: `v_thin_env` L3926、`ThinCache` L1742（`ThinCache<11>` L2194）、`reset` L2401（`thin_cache.clear()` L2496）、`intern_single_var_env` L3082、`intern_pair_var_env` L3092
- fast_eval: `src/kernel/fast_eval.rs` の先頭 doc、`disprove_equal` L4218、`fast_eval_disprove_closed_inner` L6425
- 決定木: `src/kernel/nbe_derive.rs` の先頭 doc

## 候補（最大3件）と AITP との差

### 1. 変換部分問題の共有（Courant–Leroy POPL 2026 §6）

先行技術は次のように動く。

- **実行中のプロセスを共有する。** `mkcthread` は、同じ値 id の対に対して既存の conv スレッドを生成時に返す（`cthreads_memo`）。結果が出る前のプロセスにも、複数の親がつながる。
- **両方の枝を探索する。** 頭が異なる定数どうしの比較では、どちらを展開するかで二つの枝ができる。§6.1 の frozen constants を使い、両枝を `CPar`/`CParOr` で並行または公平に交互実行して、先に答えた側を採る。
- §6.4 では、比較を始める前に両辺の同一部分項を let で共有しておく。
- §10 の `perfect 15` 比較で、Rocq 0.018 s に対し Full 9×10⁻⁵ s、Simple 0.013 s だった。一方 `f4` 連鎖では Full が −3.9 桁と悪化する。数値はいずれも小規模な合成例のものである。

AITP の対応物は次のとおりで、どれも先行技術とは仕組みが違う。

- **ConvCache は完了した対の結果だけを保存する。** VPtr 対をキーとする 4-way のキャッシュで、正の結果は常に、負の結果は汚染なし（soft bail と fast-bool がない）のときだけ入る。
  `v_conv_uncached` が返った後に挿入するので、計算中の同じ対は共有されない。
- **両枝を並行探索しない。** 同じ頭なら `v_args_eq_const` で引数を比較する。そのとき `v_probe_suffix` が、後方の引数を 128 step 上限で逐次に試す。
  それで決まらなければ `v_whnf_core` の後、ループの中で展開していく。どの経路も単一スレッドの逐次処理である。
- `v_unfold` は、NeuConst 値ごとに展開結果を memo する。§6.1 の「一度展開したら再利用する」に近いが、frozen 値によって両枝で展開状態を共有する仕組みはない。
- ExprId の hash-consing と `v_same` は、§6.4 の事前共有に近い効果を持つ。ただし let への変換はしていない。

判断: 主要な事例（`perfect`）では、完了した対の共有だけで線形になることを確認した（下記の tree スケーリング）。
実行中のプロセスの共有や両枝の公平探索は、AITP のアーキテクチャ（単一スレッドの再帰的 NbE）では大きな変更になる。
しかも、効く入力が std/cedar/init にあるという根拠を今回は得ていない。そのため A/B していない。

### 2. コンパイル型の強簡約（Grégoire–Leroy ICFP 2002）

先行技術は次のように動く。

- 開いた項を含む汎用の強簡約と β 等価判定を、抽象機械のバイトコードにコンパイルする。
- 自由変数と stuck した項は accumulator として表す。
- 計算主体の証明（4色定理）では 33–45倍速くなった。一方、Coq 標準理論の全体では 131 s が 135 s に悪化した（図6）。

AITP の対応物は特殊化された経路である。

- `fast_eval` は**閉じた項だけ**を扱う。`highest_bvar` か `highest_local` があれば対象外になる。
- 用途は、閉じた Bool 反映ゴール、`Nat` の等値、投機的な反証に限られる。stuck したら bail して NbE に戻る。
- 汎用の変換判定（開いた項・neutral・binder の下）は、NbE インタプリタ（`nbe_check`、span で 74〜76%）が担う。

判断: `fast_eval_bool` の span（1.6〜2.1%）は、今の特殊化経路の時間にすぎない。
汎用のコンパイル型強簡約に置き換えたときに得られる効果の**上限ではない**。置き換えの対象になるのは NbE 本体だからである。
論文の結果からは、一般的なライブラリでは効果が見込みにくい。ただし AITP で汎用化したときの効果は見積もっていない。実装規模が大きいので、今回は A/B していない。

### 3. 閉包環境の射影結果の再利用（AITP 独自の仮説、A/B 実施）

AITP の `v_thin_env` は、閉包の環境を、項の自由変数の mask に絞った hash-consed な疎環境に正規化する。
`thin_cache`（direct-mapped、2048 slot、キーは `(EnvPtr, mask32)`）は、base でも既に存在する。
base では、1変数・2変数の高速射影が答えを返さなかった場合だけ参照される。

trial はこの参照を、1変数・2変数の高速射影を含むすべての射影の前に移した。
広い mask（`v_thin_env_wide`）と、mask が一致したときの早期返りは変えていない。

これは先行技術から直接取った手法ではない。
smalltt（`ea99b0f`）のコードで確認できたのは次の点だけである。

- `Closure = Closure Env Tm` で、`Env` は連結リスト（`ENil`/`EDef`）である。
- `Lam` の評価は、現在の環境をそのまま捕捉する（`VLam xi (Closure e t)`）。
- 環境を自由変数に絞る処理、射影のキャッシュ、環境の hash-consing はない。

smalltt との差は、AITP が環境を絞って正規化している点にある。これは比較のための対照であり、本仮説の出典ではない。

### 候補から外したもの

- **MM0**: 検証器は conversion を検査する。証明ストリームが conversion の証明（ヒント）を与え、`verifier.c` がそれを1ステップずつ確認する。
  - `Conv` は変換の義務を積む。`Refl` は両辺が同一であることを確かめる。`Symm` は向きを入れ替え、`Cong` は同じ項構成子の引数に分解する。
  - `Unfold` は、定義の展開を unifier で照合する。
  - `ConvCut`/`ConvSave` は証明済みの変換をヒープに保存し、`ConvRef` がそれを再利用する。
  - つまり MM0 の重複除去は、変換の導出を**生成側が明示的に供給する**ことで成り立つ。Lean の NDJSON にはこのヒントがないので、入力形式を変えない限り AITP には適用できない。
  - 論文の 195±5 ms（Intel i7 3.9 GHz、単一スレッド）は、set.mm を MM0 に変換し情報を足したものの検証時間であり、比較の根拠にはならない。
- **kontroli-rs**: `convertible` は、部分問題を作業スタックで処理し、構文的に等しい対（`cn1 != cn2` の否定）だけを短絡する。
  この関数には、部分問題の結果を記録する仕組みは見当たらない。これは機構の比較であり、速度は比較していない。
  AITP の ConvCache にない手法が見当たらないので、候補にしない。
- **Vize**: clone が中断して API ツリー（`vize-rec.json`）しかなく、比較の根拠が足りないので扱わない。

## 計測条件

- base: `ee36338`。trial: base に `raw/2026-12-16-dedup/thin-cache-first.patch` を当てたもの。
- PGO: 両者とも `scripts/pgo-build.sh OUT init.ndjson`（AITP_THREADS=4）で**それぞれ新規に学習**した。コミット済みの `pgo/aitp.profdata` は使っていない。
  別々に学習したので、コード配置の違いによる命令数差がパッチ由来の差に混ざりうる。今回は各1回しかビルドしていないので、この揺らぎの大きさは測っていない。
- 計測手順: `raw/2026-12-16-dedup/measure.sh` で base と trial を交互に実行した（奇数回は base が先、偶数回は trial が先）。
  計測は `/usr/bin/time -v` と `perf stat -e instructions:u` の組で、毎回 stdout/stderr を `cmp` で照合した。
- 回数: init/std/cedar は AITP_THREADS=4 で各3回、mathlib は AITP_THREADS=8 で各3回（予定どおり全回完了）。
- 機械: WSL2・12論理コアで、他のプロセス（学習ジョブ、他エージェントの AITP 実行）と共用した。load average は 30〜38 だった。
- perf の running 率は全 24 実行で 100.00% だった（多重化なし）。
- マルチスレッド実行のため、同じバイナリでも命令数は 0.05〜0.18% ゆらぐ（下表の spread）。

## A/B 結果

| dataset | variant | n | instr 平均 (G) | instr 最小 (G) | spread % | Δ平均 % | wall 中央値 s | RSS 中央値 MiB | RSS Δ % |
|---|---|---|---|---|---|---|---|---|---|
| init | base | 3 | 21.7324 | 21.7136 | 0.182 | — | 4.43 | 202.0 | — |
| init | trial | 3 | 21.7135 | 21.7068 | 0.058 | −0.087 | 4.04 | 202.0 | −0.0 |
| std | base | 3 | 37.3072 | 37.2785 | 0.181 | — | 5.10 | 305.1 | — |
| std | trial | 3 | 37.2546 | 37.2369 | 0.074 | −0.141 | 5.11 | 304.2 | −0.3 |
| cedar | base | 3 | 55.1422 | 55.1322 | 0.047 | — | 7.27 | 412.3 | — |
| cedar | trial | 3 | 55.1318 | 55.1162 | 0.061 | −0.019 | 8.02 | 412.8 | +0.1 |
| mathlib | base | 3 | 607.1562 | 606.9604 | 0.082 | — | 75.86 | 2620.3 | — |
| mathlib | trial | 3 | 605.5499 | 605.3914 | 0.062 | −0.265 | 59.95 | 2618.4 | −0.1 |

値域で見ると次のとおりである。

- mathlib: trial の最大 605.77 G < base の最小 606.96 G。値域が分離している。
- std: trial の最大 37.27 G < base の最小 37.28 G。かろうじて分離している。
- init と cedar: 値域が重なる。

値域の分離は、PGO を別々に学習したバイナリ1組どうしの差である。パッチだけの効果とは断定できない。

wall の差（mathlib −21%、cedar +10% など）は、同じバイナリの繰り返し間でも同程度にゆれた。
並行する他プロセスの負荷、スケジューリング、WSL 環境などの外部要因と区別できないので、変更の効果とは見なさない。

mathlib の wall（55.8〜76.9 s）は、前回の 12-15 計測（34.91 s）とは比較できない。条件が次の点で異なるためである。

- rev: 前回は `3dd5bdc`、今回は `ee36338`
- スレッド数: 前回は既定（`available_parallelism`、上限 24）、今回は 8 に固定
- PGO: 前回はコミット済みプロファイル、今回は init だけで新規学習
- ランナー: 前回は `lka.py`、今回は `measure.sh`
- 負荷: 計測時の負荷が異なる

正しさの確認（試験した範囲内）:

- 全 24 実行が exit 0 で、base と trial の stdout/stderr は一致した（mathlib は `checked 721845 declaration(s)`）。
- trial の arena（`--no-large --skip 'bad/perf/ite-taken-branch-bad*'`）は、bad 97 件すべて拒否（誤受理 0）、good 140 件すべて受理（回帰 0）、declined 0 だった。tutorial 141 件も通過した。
- trial では `cargo test` と `cargo test --features profile` が通過した（warning 0）。

### trial が同じ結果を返す理由（キー・寿命・同じ射影）

試験の通過に加えて、コードの構造から次の3点が言える。

1. **キーは完全一致で照合される。**
   - `ThinSlot` は `ep`・`mask`・`epoch` を保持し、`get` は3つすべての一致を確かめる。ハッシュの index だけでは照合しない。
   - キャッシュを使うのは `u32::try_from(mask)` が成功した場合だけで、mask の切り詰めは起きない。
   - 2³² 以上の mask は従来どおりキャッシュを通らない。bit 63 の overflow は `v_thin_env_wide` に回る。
2. **値は `(ep, mask)` だけで決まる。**
   - 保存される値は、miss のときに `v_project_env(ep, cmask, mask)` で計算した結果そのものである。
   - `cmask` は `ep` から読む。`term` は `mask = v_free_bvars(term)` を通してしか結果に影響しない。
   - `v_project_env` の中身は、base の高速射影と slow path をそのまま移したものである。そのため hit で返る値は、同じ `(ep, mask)` に対して base の計算経路が返す値と同じになる。
   - 変数が見つからないときに `Some(ep)` を返す分岐も、同じ入力に対して決定的である。
   - この論法は、base が slow path の結果をキャッシュするときに既に頼っているものと同じである。trial はその適用範囲を ≤2変数の射影に広げただけである。
3. **キャッシュの寿命は参照先と同じである。**
   - `thin_cache.clear()`（epoch を進める）は `NbeState::reset` にあり、`bump.reset()`、`single_var_envs`/`pair_var_envs`/`sparse_envs` の intern 表の破棄と同じ関数の中で走る。
   - 本番コードで `bump.reset()` を呼ぶ箇所はこの `reset` だけで、ほかの呼び出しはテストの中にしかない。
   - そのため、保存した `EnvPtr` とその参照先が無効になるときには、エントリも必ず見えなくなる。
   - trial が新たに保存する ≤2変数の結果（`intern_single_var_env`/`intern_pair_var_env` の返り値）も、同じ session の intern 表に属するので、寿命は一致する。

## 計数器による仕組みの確認

`raw/2026-12-16-dedup/thin-counters.patch` は、trial に計数器だけを足したもので、`--features profile` の別ビルドで使った。本番には入れない。
init/std/cedar（4 threads）を1回ずつ実行した（`instr-counters.tsv`）。
計数したのは trial のビルドだけで、base の hit 分布は測っていない。

| input | thin 呼び出し | mask 一致で早期返り | cache hit | うち ≤2変数 | miss ≤2変数 | miss ≥3変数 | wide |
|---|---|---|---|---|---|---|---|
| init | 12.78M | 4.06M | 2.48M | 1.58M | 3.22M | 2.82M | 0.02M |
| std | 21.39M | 6.35M | 4.02M | 2.37M | 5.18M | 5.17M | 0.06M |
| cedar | 30.82M | 7.95M | 5.42M | 3.60M | 8.31M | 6.76M | 1.20M |

- 「≤2変数」は popcount だけで分類している。base のキャッシュは、厳密に「3変数以上」の射影だけを扱うわけではない。
  base でも次のような ≤2変数の射影は高速路で返らず、キャッシュに達する。
  - `cmask == 0` の連結環境で、mask が 3 以外の2変数（例: 5）の場合
  - mask が 3 で、2番目のノードが疎環境の場合
  - 疎環境が mask を包含しない場合
  - 環境が wide の場合

  したがって「≤2変数の hit」2.37M（std）は、trial で**新たに**効いた hit の上限であって、実数ではない。
- trial はキャッシュの中身自体を変える。≤2変数のエントリが 2048 slot を取り合うので、≥3変数の hit 率も base とは異なりうる。この点は測っていない。
- 1回あたりの節約命令数も測っていない。新規の hit 1回あたり数十命令と仮定すると std 総命令の 0.1% 台になり、実測の −0.14% と同じ桁になる。
  ただし仮定と上限の数字に基づく整合確認にすぎない。PGO の学習差が混ざる実測値との一致は、偶然でもありうる。
- ≤2変数の miss（std で 5.18M 回）では、trial は従来の高速路に加えてキャッシュの参照と書き込みを払う。

同じ実行の span で見ると、self 時間の 74〜76% が `nbe_check` だった。`fast_eval_bool` は 1.6〜2.1%、`fast_eval_disprove` は 0.00〜0.02% である。
std の変換は `conv_same_fast` 21.25M、`conv_hit` 2.36M、`conv_miss` 5.14M だった。
これらの計数は、変換の重複が ConvCache と同一性判定でどれだけ止まっているかを示す。止まらずに残った重複の量は示さない（miss の中に同等な対がどれだけあるかは測っていない）。

## 補足: `perfect` 事例のスケーリング（POPL §10）

arena `tests/perf/repeated-subproblem.lean` と同じ宣言を、n=10〜640 で生成した（`gen-tree.sh`。`Tree640.lean` は n だけを書き換えたもの）。
lean4export（`Tree$n -- kernel_repeated_subproblem`）で書き出し、各 n で base と trial を3回ずつ実行した（`tree-runs.tsv`、命令数の平均、単位 M）。

| n | 10 | 20 | 40 | 80 | 160 | 320 | 640 |
|---|---|---|---|---|---|---|---|
| base | 1.248 | 1.386 | 1.668 | 2.269 | 3.467 | 5.892 | 60.359 |
| trial | 1.251 | 1.388 | 1.670 | 2.270 | 3.466 | 5.888 | 60.368 |

- n=320 までは、n が1増えるごとに約 1.5万命令ずつ増えた。
  計数でも `conv_miss` は n=320 で 322、n=640 で 642 と、n+2 で推移した。
  2ⁿ 個の同等な対は、完了した対のキャッシュと hash-consing で共有されている。
- n=640 の跳ね上がりについて、コードと観測で確かめたことは次のとおりである。
  - `v_conv_uncached_body_inner` は、1つの変換ループで 4,000 conversion step を超えると、閉じた項の組に一度だけ `v_race_disprove` を呼ぶ（L7647）。
  - 1回目の試行は `fast_eval_disprove_closed_metered` を予算 20万 fast step で実行する。
  - 反証できずに予算を使い切ると、race を登録する。
  - 以降は `v_step` が 4096 step ごとに `v_race_tick` を呼ぶ。許容量 `32 × NbE steps − 消費済み投機 step` が前回予算の4倍以上になったときだけ再試行する。
  - したがって再試行分を含めた宣言ごとの累計は、1回目の試行（`v_race_disprove` の呼び出しごとに最大20万）を除けば、NbE step の32倍で抑えられる。
  - 観測では、n=640 で `fast_eval_disprove` の span は1回だけ（self 時間の 56.65%）で、n=320 では0回だった。tick による再試行は起きていない。
  - 1回目の試行が予算を使い切ったのか、途中で bail したのかは記録していない。
- `disprove_equal`（`fast_eval.rs` L4218）は、比較スタックで両辺を whnf する。短絡するのは handle が同一の場合だけで、比較済みの対を memo しない。
  `perfect` の両辺は別々に構築されるので、handle が一致することは少ない。同等な部分木の対を 2ⁿ 回たどるので、予算内に反証も一致判定も終わらないと考えられる。
- 比較済みの対を memo すれば、この事例は線形に戻る見込みがある。ただし**実装・計測していない、未検証の見込み**である。std/cedar/init では同 span が 0.02% 以下なので、優先度は低い。
- 全実行で `checked 5 declaration(s)`、exit 0 だった。

## 再現

```sh
# trial ワークツリーを作る（base の上で）
git apply profiling/raw/2026-12-16-dedup/thin-cache-first.patch
# 計数器版は、さらに順に当てる
git apply profiling/raw/2026-12-16-dedup/thin-counters.patch

# base/trial それぞれで
AITP_THREADS=4 scripts/pgo-build.sh /path/base-bin  ../lean-kernel-arena/_build/tests/init.ndjson
AITP_THREADS=4 scripts/pgo-build.sh /path/trial-bin ../lean-kernel-arena/_build/tests/init.ndjson
bash profiling/raw/2026-12-16-dedup/measure.sh base-bin trial-bin ../lean-kernel-arena/_build/tests out init std cedar
AITP_THREADS=8 bash profiling/raw/2026-12-16-dedup/measure.sh base-bin trial-bin ../lean-kernel-arena/_build/tests out-ml mathlib
python3 -I profiling/raw/2026-12-16-dedup/summarize.py out/runs.tsv out-ml/runs.tsv
```

- 二つの patch は、`ee36338` の上で順に `git apply --check` が通ることを確認した。`a262ccd` でも、対象の2ファイルは同一である。
- 計数器版は `cargo build --release --features profile` でビルドし、`AITP_PROF=json AITP_PROF_JSON=...` を指定して実行する。
- `gen-tree.sh` は、ELAN_TOOLCHAIN=leanprover/lean4:v4.34.1 と、ローカルの lean4export のパスを前提にしている。
