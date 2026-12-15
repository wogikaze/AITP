# 短時間ケースの最大 RSS: リンカーと関数順の検証（2026-12-16、issue #1）

## 結論

- **既定のリンカーは変えない（既定化しない）。** 本番のコード、スクリプト、PGO プロファイルは無変更である。試した実装は記録として `raw/2026-12-16-link-order/experimental/` に patch で残す。
- **同じ PGO プロファイルの下では、関数順（init での初回呼び出し順）は利益を生まなかった。** 利益を生んだのは lld へのリンカー変更のほうだった。
- **lld だけでは issue の ❌ はほぼ減らない。** 最新のインターリーブ表（`f4023fa`）で RSS ❌ の代表ケース 22 件のうち、lld 単独の候補で勝ちに変わったのは cold で 0 件、warm で 1 件だった。
- **std の wall は未確定である。** 4通りを交互に計測しても、同一機上の他の負荷（load average 6→14.6）のため、すべての値域が重なった。退行とも改善とも判定していない。
- RSS は、実行ファイルのページキャッシュの状態をそろえた2条件で測った。
  - cold は、各実行の前に全バリアントを `posix_fadvise(DONTNEED)` で退避した状態。
  - warm は、退避した後に `read()` で読み戻した状態。
  - そろえないと、同じバイナリでも数百 KiB ゆれた。
- 単発の exit 0（`bad/bugs/large-elim-param`）は、**誤受理と確認できていない**。記録の入れ子（GNU time → perf → aitp）では、aitp がシグナルで終了しても exit 0 と記録されうる。wrapper 由来の可能性があるという指摘にとどめる。証跡は `raw/2026-12-16-link-order/exit0-large-elim-param.md` にある（元の記録なので、計測環境のパスをそのまま含む）。

## 背景: RSS の超過はコードページから来ている

`exit_group` 時点の `/proc/PID/smaps` を見ると、tutorial/110_unitEta3 の RSS 3280 kB のうち、実行ファイル由来のページが 2880 kB、匿名メモリ（ヒープとスタック）が 396 kB だった。
空の入力では、それぞれ 1120 kB と 376 kB である。
小さな入力の実行でも、2.9 MB の `.text` のうち 64 KiB の窓 37 個に触れていた（page fault の fault-around の単位）。
したがって、データの表を遅延確保しても、匿名分の数百 KiB しか削れない。この観察から、表の遅延確保ではなくコードの配置を対象にした。

## 試した実装（不採用、patch として保存）

| 記録 | 内容 | patch（`experimental/`） |
|---|---|---|
| `90daccc`（隔離 worktree の実験コミット、取り込まない） | PGO の学習時に初回呼び出し順も記録し（`-pgo-temporal-instrumentation`、`llvm-profdata order`）、`pgo/aitp.order` の順に lld でリンクする。profdata も更新した | `order-link-90daccc.patch`。scripts、README、`pgo/aitp.order` を含む。更新後の profdata（バイナリ）は含まないので、追試では `scripts/pgo-build.sh --update init.ndjson` で作り直す（同一にはならない） |
| `031d00c`（同上、取り込まない） | PGO が効く x86_64 musl の `aitp` だけを、rustup 同梱の lld でリンクする。カスタムリンカー、他ターゲット、外部 profile-use では従来どおり | `lld-link-031d00c.patch`。scripts と README のみ |

- 2つの patch は、どちらも `b67c144` と `f4023fa` の上で `git apply --check` が通ることを確認した。**どちらも実験用で、本番には適用しない。**
- `031d00c` について確認したこと:
  - `rustc-pgo-test.sh` の偽 rustc による 16 ケースが、sh と dash の両方で通った。repo root と sysroot には、空白、`[a]*`、コンマを含むパスを使った。
  - `-C linker=cc` を指定した実ビルドは、base とバイト単位で一致した（フォールバック）。
  - `cargo test` と `cargo test --features profile` は、ともに 99 passed、warning 0 だった。
  - arena（`--no-large --skip 'bad/perf/ite-taken-branch-bad*'`）は、bad 97 件すべて拒否、good 140 件すべて受理、declined 0 だった。
  - コミットしたツリーを再ビルドすると、計測したバイナリとバイト単位で一致した。

## 切り分け（同じ新 profdata の1つの LTO オブジェクトから再リンク）

`90daccc` の LTO オブジェクトを保存し、GNU ld、lld の順序なし、lld の順序ありの3通りに再リンクした。順序ありは `90daccc` のビルドとバイト単位で一致した。
代表 26 件は、短時間 193 件から8件ごとに選んだ 25 件と init-prelude である（`rep-cases.txt`）。各条件で2回測った。

| 比較 | cold RSS 中央値（改善 / 悪化） | warm RSS 中央値（改善 / 悪化） | 命令数 |
|---|---|---|---|
| base → GNU ld（profdata 更新のみ） | ±0（0 / 0） | ±0（1 / 0） | +0.01% / −0.00% |
| GNU ld → lld | −76 KiB（22 / 4） | −296 KiB（26 / 0） | +0.02% / +0.03% |
| lld → lld + 順序 | +4 KiB（11 / 14） | +164 KiB（7 / 17） | ±0.00% |
| base → `031d00c`（元 profdata + lld、3回） | −16 KiB（12 / 3） | −116 KiB（11 / 4） | +0.04% / +0.03% |

改善 / 悪化は、値域が分離した件数である。

- lld の効果の大きさは、リンクするオブジェクトによって変わった。試した3つのオブジェクト（PGO なし、新 profdata、元 profdata）すべてで改善の向きだったが、配置の偶然に左右される。
- **issue の表に対して**: `f4023fa` の `profiling/arena-table.md` には、AITP 行の RSS ❌ が 174 件ある（bugs 36、tutorial 109、other 5、corner-cases 1、perf 20、集計行 3）。wall ❌ は 120 件あるが、1回ずつの計測である。
  - 代表 26 件のうち表で RSS ❌ の 22 件では、残る差が 500〜900 KiB で、lld の利益（約 100〜300 KiB）の数倍ある。
  - `031d00c` で勝ちに変わったのは cold で 0 件、warm で 1 件だった。
- **std の wall と CPU**: 4通り（base、GNU ld、lld、lld + 順序）を warm で交互に6回ずつ測ったが、すべての値域が重なった（`sep-std.tsv`）。計測中に load average が 6 から 14.6 に上がったため、判定しない。
  - `90daccc` 単独で見えた中央値 +8% は、値域の幅の中に収まる。profdata だけが違う base と GNU ld でも、値域は 2.28〜3.87 s と 2.70〜3.58 s に広がっていた。
  - `031d00c` では、std の wall −3%、CPU −1% で、値域は重なった。
- 大規模入力（`031d00c`、warm、3回）では、命令数が ±0.05%、RSS が init +0.5%、std −1.0%、cedar −1.4% だった。

## ファイル

- `abn.py`, `pc.py`, `summ-n.py`: N バリアントの A/B。各実行の前に `PC_MODE=evict|warm` でページキャッシュをそろえる。
  - 包み方は perf stat → GNU time → 実行ファイルで、記録される終了コードは実行ファイル自身のもの。
  - バリアントごとに、1番目のバリアントとの stdout/stderr の一致も記録する。
- `ab.py`, `summ-ab.py`: 2バリアント版（`90daccc` の計測に使った）。
- `save-link.sh`, `relink-variant.sh`: 実験用。最終リンクの入力を `AITP_LINK_SAVE` に保存し、GNU ld、lld、lld + 順序で再リンクする。
- `rustc-pgo-test.sh`: 実験 patch 版の `scripts/rustc-pgo` を偽の rustc で検査する。
- `sep-*.tsv`: 切り分け。`amend-*.tsv`: `031d00c` の計測。`final-*.tsv`: `90daccc` の計測。`competitors-short.tsv`: 競合を1回ずつ取った値（`sh -c` で包む lka.py 方式）。
- `experimental/*.patch`: 不採用の実装。

## 再現

パスはすべて変数で渡す。`ARENA` は lean-kernel-arena の checkout、`TESTS` は arena の tarball を展開したディレクトリ（`target/arena` など）。

```sh
R=profiling/raw/2026-12-16-link-order
WORK=$(mktemp -d)          # 実験用の作業ディレクトリ
# 1. base を通常どおりビルドして退避する
cargo build --release && cp target/x86_64-unknown-linux-musl/release/aitp "$WORK/base-bin"
# 2. 実験 patch を当てた隔離 worktree でリンク入力を保存する（本番には適用しない）
git worktree add --detach "$WORK/exp" HEAD && (cd "$WORK/exp" && git apply "$OLDPWD/$R/experimental/order-link-90daccc.patch" \
  && scripts/pgo-build.sh --update "$ARENA/_build/tests/init.ndjson" \
  && AITP_LINK_SAVE="$WORK/saved" CARGO_TARGET_X86_64_UNKNOWN_LINUX_MUSL_LINKER="$OLDPWD/$R/save-link.sh" cargo build --release)
# 3. 同じオブジェクトを3通りに再リンクする
for v in bfd lld lld-order; do AITP_LINK_SAVE="$WORK/saved" bash $R/relink-variant.sh "$WORK/var-$v" $v; done
# 4. 代表ケースを cold と warm で比べる
sed "s#^#$TESTS/#" $R/rep-cases.txt > "$WORK/cases.txt"
for m in evict warm; do
  PC_MODE=$m xargs python3 -I $R/abn.py "$WORK/sep-$m.tsv" 2 \
    "base=$WORK/base-bin,bfd=$WORK/var-bfd,lld=$WORK/var-lld,order=$WORK/var-lld-order" < "$WORK/cases.txt"
  python3 -I $R/summ-n.py "$WORK/sep-$m.tsv" base:bfd,bfd:lld,lld:order
done
# 5. 実験版の rustc-pgo の検査
git worktree add --detach "$WORK/lld" HEAD && (cd "$WORK/lld" && git apply "$OLDPWD/$R/experimental/lld-link-031d00c.patch")
sh $R/rustc-pgo-test.sh "$WORK/lld/scripts/rustc-pgo"   # 031d00c 版で 16 PASS
```

`--update` は profdata を作り直すので、手順2のオブジェクトは `90daccc` とバイト単位では一致しない。数値も再学習によって変わりうる。
