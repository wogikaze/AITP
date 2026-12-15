# Arena の時間と最大 RSS

[2026-12-16 に同一機で、全チェッカーをテストごとに交互に実行した計測](2026-12-16-arena-interleaved.md)（`scripts/arena-interleaved.py`、計測自体は lka.py の `run_checker_on_test`）を使用。AITP は rev `73b3b13`。計測中は同一機上の他プロセスで load average が約 30（終盤は 8 前後）あり、絶対値は上振れを含むが、各テストは全チェッカーが続けて測られるので同じ条件で比較できる。lean4lean / official / official-nightly は遅く、どの行でも最小にならないため、テスト一覧の先頭 65 件（bugs・corner-cases・cedar・init・init-prelude・other と perf の先頭 10 件）のみ交互計測に含め、残りは 2026-12-14 の値のまま。AITP比は **AITP ÷ 他チェッカーの最小値**。分野別・ケース別の行は、時間の AITP比が悪い順（同じなら RSS の AITP比が悪い順）に並べた。✅ は AITP の方が小さく、❌ は大きい。＝ は同値。判定には丸め前の値を使う。

各行の全ケースに正解した外部チェッカーから、時間と RSS の最小値を別々に選んだ。AITP の4スレッド版は比較対象外。分野別の時間は経過時間の合計、RSS はピークの最大値。各ケースの計測は1回。

[生データ](raw/arena-local-latest.json)から `python3 scripts/arena-table.py > profiling/arena-table.md` で再生成できる。

## 集計と大規模ケース

| 分野/name | AITP time | min time | AITP比 | AITP RSS | min RSS | AITP比 |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: |
| 全体（242件） | 22.218 s | 73.368 s (gruszka) | ✅ 0.303× | 515.445 MiB | 1190.055 MiB (gruszka) | ✅ 0.433× |
| 小規模（237件） | 10.604 s | 52.828 s (gruszka) | ✅ 0.201× | 109.035 MiB | 1190.055 MiB (gruszka) | ✅ 0.092× |
| 大規模（5件） | 11.613 s | 20.540 s (gruszka) | ✅ 0.565× | 515.445 MiB | 753.340 MiB (gruszka) | ✅ 0.684× |
| corner-cases（1件） | 44.713 ms | 40.769 ms (nanoda) | ❌ 1.097× | 3.004 MiB | 2.660 MiB (nanoda) | ❌ 1.129× |
| bugs（41件） | 1.957 s | 2.205 s (nanoda) | ✅ 0.888× | 5.879 MiB | 4.367 MiB (nanoda) | ❌ 1.346× |
| tutorial（141件） | 1.885 s | 2.503 s (nano-lean) | ✅ 0.753× | 3.629 MiB | 17.340 MiB (slean) | ✅ 0.209× |
| other（10件） | 452.102 ms | 613.344 ms (nano-lean) | ✅ 0.737× | 3.754 MiB | 19.754 MiB (slean) | ✅ 0.190× |
| perf（44件） | 6.265 s | 35.246 s (gruszka) | ✅ 0.178× | 109.035 MiB | 1190.055 MiB (gruszka) | ✅ 0.092× |
| init-prelude | 116.033 ms | 111.314 ms (nano-lean) | ❌ 1.042× | 11.254 MiB | 8.027 MiB (nanoda) | ❌ 1.402× |
| cedar | 4.816 s | 7.314 s (gruszka) | ✅ 0.658× | 515.445 MiB | 631.094 MiB (gruszka) | ✅ 0.817× |
| reachability | 1.824 s | 3.030 s (nano-lean) | ✅ 0.602× | 86.969 MiB | 397.781 MiB (slean) | ✅ 0.219× |
| init | 1.841 s | 3.079 s (gruszka) | ✅ 0.598× | 290.488 MiB | 391.652 MiB (gruszka) | ✅ 0.742× |
| std | 3.016 s | 5.266 s (gruszka) | ✅ 0.573× | 383.277 MiB | 487.059 MiB (gruszka) | ✅ 0.787× |

## corner-cases

| 分野/name | AITP time | min time | AITP比 | AITP RSS | min RSS | AITP比 |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: |
| corner-cases/proof-param-ok | 44.713 ms | 40.769 ms (nanoda) | ❌ 1.097× | 3.004 MiB | 2.660 MiB (nanoda) | ❌ 1.129× |

## bugs

| 分野/name | AITP time | min time | AITP比 | AITP RSS | min RSS | AITP比 |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: |
| bugs/inductive-split-all | 75.251 ms | 35.823 ms (nano-lean) | ❌ 2.101× | 3.129 MiB | 2.535 MiB (nanoda) | ❌ 1.234× |
| bugs/str-lit-utf8-bad | 90.398 ms | 52.211 ms (nano-lean) | ❌ 1.731× | 5.879 MiB | 4.367 MiB (nanoda) | ❌ 1.346× |
| bugs/proj-of-param-prop | 44.264 ms | 28.766 ms (nanoda) | ❌ 1.539× | 3.254 MiB | 2.957 MiB (nanoda) | ❌ 1.100× |
| bugs/large-elim-prop-bool | 43.707 ms | 29.647 ms (nanoda) | ❌ 1.474× | 3.504 MiB | 2.992 MiB (nanoda) | ❌ 1.171× |
| bugs/eta-ctor-alias | 48.149 ms | 34.932 ms (nano-lean) | ❌ 1.378× | 3.504 MiB | 2.957 MiB (nanoda) | ❌ 1.185× |
| bugs/closure-level-subst | 46.583 ms | 33.960 ms (nanoda) | ❌ 1.372× | 3.504 MiB | 2.832 MiB (nanoda) | ❌ 1.237× |
| bugs/rec-type-proof-irrel | 49.829 ms | 36.659 ms (nanoda) | ❌ 1.359× | 3.504 MiB | 2.895 MiB (nanoda) | ❌ 1.211× |
| bugs/rec-k-lie | 44.129 ms | 32.539 ms (nanoda) | ❌ 1.356× | 2.754 MiB | 2.895 MiB (nanoda) | ✅ 0.951× |
| bugs/nat-rec-k-lie | 84.418 ms | 63.004 ms (nano-lean) | ❌ 1.340× | 3.129 MiB | 2.801 MiB (nanoda) | ❌ 1.117× |
| bugs/proj-non-structure | 56.217 ms | 44.914 ms (nano-lean) | ❌ 1.252× | 3.254 MiB | 2.883 MiB (nanoda) | ❌ 1.129× |
| bugs/inductive-forged-all | 41.069 ms | 36.442 ms (con-ron) | ❌ 1.127× | 3.004 MiB | 2.500 MiB (nanoda) | ❌ 1.202× |
| bugs/open-term-cache-context | 62.569 ms | 55.540 ms (nanoda) | ❌ 1.127× | 3.254 MiB | 2.832 MiB (nanoda) | ❌ 1.149× |
| bugs/unit-rec-rule | 41.578 ms | 38.064 ms (nanoda) | ❌ 1.092× | 2.754 MiB | 2.926 MiB (nanoda) | ✅ 0.941× |
| bugs/level-imax-leq | 61.357 ms | 57.042 ms (nano-lean) | ❌ 1.076× | 2.504 MiB | 2.895 MiB (nanoda) | ✅ 0.865× |
| bugs/rec-rule-proof-irrel | 47.231 ms | 44.828 ms (nanoda) | ❌ 1.054× | 3.504 MiB | 2.895 MiB (nanoda) | ❌ 1.211× |
| bugs/nat-rec-rules | 49.002 ms | 47.035 ms (con-leche) | ❌ 1.042× | 2.504 MiB | 2.816 MiB (nanoda) | ✅ 0.889× |
| bugs/level-imax-normalization | 51.828 ms | 51.777 ms (nanoda) | ❌ 1.001× | 3.379 MiB | 2.820 MiB (nanoda) | ❌ 1.198× |
| bugs/ctor-num-fields | 43.642 ms | 43.724 ms (con-ron) | ✅ 0.998× | 3.504 MiB | 3.020 MiB (nanoda) | ❌ 1.160× |
| bugs/rec-missing-ih | 51.691 ms | 52.801 ms (nanoda) | ✅ 0.979× | 4.129 MiB | 3.703 MiB (nanoda) | ❌ 1.115× |
| bugs/nat-shift-huge | 60.901 ms | 63.212 ms (nanoda) | ✅ 0.963× | 4.004 MiB | 3.422 MiB (nanoda) | ❌ 1.170× |
| bugs/const-level-arity | 43.093 ms | 45.646 ms (nanoda) | ✅ 0.944× | 3.129 MiB | 2.957 MiB (nanoda) | ❌ 1.058× |
| bugs/pi-closure-context | 59.828 ms | 63.890 ms (nanoda) | ✅ 0.936× | 3.504 MiB | 2.895 MiB (nanoda) | ❌ 1.211× |
| bugs/nat-log2-not-native-bad | 40.722 ms | 44.323 ms (nano-lean) | ✅ 0.919× | 3.754 MiB | 2.918 MiB (nanoda) | ❌ 1.286× |
| bugs/nested-name-capture | 35.205 ms | 39.303 ms (nanoda) | ✅ 0.896× | 3.504 MiB | 2.895 MiB (nanoda) | ❌ 1.211× |
| bugs/proj-of-stuck-prop | 45.758 ms | 53.520 ms (nano-lean) | ✅ 0.855× | 4.129 MiB | 3.457 MiB (nanoda) | ❌ 1.194× |
| bugs/nested-unused-param | 49.967 ms | 58.686 ms (nano-lean) | ✅ 0.851× | 3.629 MiB | 3.016 MiB (nanoda) | ❌ 1.203× |
| bugs/rec-rule-wrong-arg | 44.893 ms | 53.484 ms (nano-lean) | ✅ 0.839× | 3.504 MiB | 3.020 MiB (nanoda) | ❌ 1.160× |
| bugs/orphan-rec | 41.034 ms | 49.742 ms (nanoda) | ✅ 0.825× | 2.379 MiB | 2.617 MiB (nanoda) | ✅ 0.909× |
| bugs/str-lit-utf8 | 69.816 ms | 86.619 ms (nanoda) | ✅ 0.806× | 5.004 MiB | 3.867 MiB (nanoda) | ❌ 1.294× |
| bugs/proj-of-imax-prop | 49.150 ms | 61.223 ms (nanoda) | ✅ 0.803× | 3.504 MiB | 2.879 MiB (nanoda) | ❌ 1.217× |
| bugs/nested-rec-hijack | 44.845 ms | 56.219 ms (nano-lean) | ✅ 0.798× | 3.379 MiB | 2.957 MiB (nanoda) | ❌ 1.143× |
| bugs/nat-log2-not-native | 31.737 ms | 40.202 ms (nanoda) | ✅ 0.789× | 3.504 MiB | 2.887 MiB (nanoda) | ❌ 1.214× |
| bugs/k-rec-conv | 42.762 ms | 56.863 ms (nano-lean) | ✅ 0.752× | 3.504 MiB | 2.957 MiB (nanoda) | ❌ 1.185× |
| bugs/proj-of-subst-prop | 39.760 ms | 52.916 ms (nanoda) | ✅ 0.751× | 4.254 MiB | 3.445 MiB (nanoda) | ❌ 1.235× |
| bugs/constlevels | 47.777 ms | 63.761 ms (nanoda) | ✅ 0.749× | 3.629 MiB | 2.742 MiB (nanoda) | ❌ 1.323× |
| bugs/loose-bvar-value | 44.520 ms | 61.541 ms (nanoda) | ✅ 0.723× | 3.004 MiB | 2.793 MiB (nanoda) | ❌ 1.076× |
| bugs/nested-rec-rule-nfields | 32.937 ms | 50.830 ms (nanoda) | ✅ 0.648× | 3.504 MiB | 3.082 MiB (nanoda) | ❌ 1.137× |
| bugs/rec-of-subst-prop | 34.460 ms | 59.849 ms (nanoda) | ✅ 0.576× | 4.254 MiB | 3.543 MiB (nanoda) | ❌ 1.201× |
| bugs/quot-bad-type | 29.063 ms | 56.441 ms (nanoda) | ✅ 0.515× | 3.254 MiB | 2.816 MiB (nanoda) | ❌ 1.155× |
| bugs/rec-rule-proof-irrel-nested | 24.829 ms | 64.228 ms (nanoda) | ✅ 0.387× | 3.504 MiB | 3.020 MiB (nanoda) | ❌ 1.160× |
| bugs/large-elim-param | 11.375 ms | 31.456 ms (nanoda) | ✅ 0.362× | 3.129 MiB | 2.793 MiB (nanoda) | ❌ 1.120× |

## tutorial

| 分野/name | AITP time | min time | AITP比 | AITP RSS | min RSS | AITP比 |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: |
| tutorial/067_pprodRec | 42.538 ms | 11.727 ms (nanoda) | ❌ 3.627× | 3.254 MiB | 2.793 MiB (nanoda) | ❌ 1.165× |
| tutorial/100_ruleKbad | 33.077 ms | 10.801 ms (nanoda) | ❌ 3.062× | 3.504 MiB | 2.730 MiB (nanoda) | ❌ 1.283× |
| tutorial/043_eqType | 38.883 ms | 13.225 ms (nanoda) | ❌ 2.940× | 3.004 MiB | 2.867 MiB (nanoda) | ❌ 1.048× |
| tutorial/069_eqRec | 45.315 ms | 15.441 ms (nanoda) | ❌ 2.935× | 3.254 MiB | 2.758 MiB (nanoda) | ❌ 1.180× |
| tutorial/073_BogusRecursor | 25.496 ms | 9.394 ms (con-ron) | ❌ 2.714× | 3.254 MiB | 2.867 MiB (nanoda) | ❌ 1.135× |
| tutorial/039_andType | 38.431 ms | 16.443 ms (nano-lean) | ❌ 2.337× | 3.129 MiB | 2.641 MiB (nanoda) | ❌ 1.185× |
| tutorial/070_nRec | 17.571 ms | 7.660 ms (nanoda) | ❌ 2.294× | 3.254 MiB | 2.641 MiB (nanoda) | ❌ 1.232× |
| tutorial/064_twoBoolRec | 24.760 ms | 10.990 ms (nanoda) | ❌ 2.253× | 3.254 MiB | 2.766 MiB (nanoda) | ❌ 1.177× |
| tutorial/066_prodRec | 24.322 ms | 11.446 ms (nanoda) | ❌ 2.125× | 3.254 MiB | 2.766 MiB (nanoda) | ❌ 1.177× |
| tutorial/038_twoBool | 33.112 ms | 16.407 ms (nanoda) | ❌ 2.018× | 3.129 MiB | 2.801 MiB (nanoda) | ❌ 1.117× |
| tutorial/091_projProp3 | 20.627 ms | 11.412 ms (nanoda) | ❌ 1.807× | 3.254 MiB | 2.797 MiB (nanoda) | ❌ 1.163× |
| tutorial/042_pUnitType | 27.795 ms | 15.378 ms (nanoda) | ❌ 1.807× | 3.254 MiB | 2.641 MiB (nanoda) | ❌ 1.232× |
| tutorial/092_projProp4 | 17.718 ms | 10.136 ms (nanoda) | ❌ 1.748× | 3.504 MiB | 2.887 MiB (nanoda) | ❌ 1.214× |
| tutorial/115_funEtaDep | 24.925 ms | 14.381 ms (nano-lean) | ❌ 1.733× | 3.254 MiB | 2.766 MiB (nanoda) | ❌ 1.177× |
| tutorial/002_badDef | 14.761 ms | 8.530 ms (nanoda) | ❌ 1.730× | 2.754 MiB | 2.809 MiB (nanoda) | ✅ 0.981× |
| tutorial/081_listRecReduction | 21.424 ms | 12.587 ms (nanoda) | ❌ 1.702× | 3.504 MiB | 2.992 MiB (nanoda) | ❌ 1.171× |
| tutorial/126_quotMkType | 12.589 ms | 7.579 ms (nanoda) | ❌ 1.661× | 3.254 MiB | 2.824 MiB (nanoda) | ❌ 1.152× |
| tutorial/062_emptyRec | 17.331 ms | 10.519 ms (nanoda) | ❌ 1.648× | 3.254 MiB | 2.797 MiB (nanoda) | ❌ 1.163× |
| tutorial/027_levelMaxAbsorb | 15.655 ms | 9.625 ms (nanoda) | ❌ 1.626× | 2.754 MiB | 2.641 MiB (nanoda) | ❌ 1.043× |
| tutorial/011_nonTypeAxiom | 14.850 ms | 9.342 ms (nanoda) | ❌ 1.590× | 3.129 MiB | 2.797 MiB (nanoda) | ❌ 1.119× |
| tutorial/071_rbTreeRef | 13.860 ms | 8.874 ms (nanoda) | ❌ 1.562× | 3.629 MiB | 2.762 MiB (nanoda) | ❌ 1.314× |
| tutorial/080_nRecReduction | 13.647 ms | 8.759 ms (nanoda) | ❌ 1.558× | 3.504 MiB | 2.605 MiB (nanoda) | ❌ 1.345× |
| tutorial/044_natDef | 22.327 ms | 15.005 ms (nanoda) | ❌ 1.488× | 3.129 MiB | 2.730 MiB (nanoda) | ❌ 1.146× |
| tutorial/129_quotSoundType | 10.992 ms | 7.467 ms (nanoda) | ❌ 1.472× | 3.379 MiB | 2.742 MiB (nanoda) | ❌ 1.232× |
| tutorial/004_dependentType | 12.903 ms | 9.276 ms (nanoda) | ❌ 1.391× | 3.004 MiB | 2.793 MiB (nanoda) | ❌ 1.076× |
| tutorial/053_inductInIndex | 14.082 ms | 10.282 ms (nano-lean) | ❌ 1.370× | 2.504 MiB | 2.887 MiB (nanoda) | ✅ 0.867× |
| tutorial/055_reduceCtorParam.mk | 11.510 ms | 8.501 ms (nanoda) | ❌ 1.354× | 3.379 MiB | 2.730 MiB (nanoda) | ❌ 1.237× |
| tutorial/032_peano3 | 24.382 ms | 18.351 ms (nanoda) | ❌ 1.329× | 3.379 MiB | 2.801 MiB (nanoda) | ❌ 1.206× |
| tutorial/122_rtreeRecReduction | 11.139 ms | 8.420 ms (nanoda) | ❌ 1.323× | 3.504 MiB | 2.660 MiB (nanoda) | ❌ 1.317× |
| tutorial/138_dup_ctor_rec | 9.655 ms | 7.346 ms (nanoda) | ❌ 1.314× | 2.629 MiB | 2.516 MiB (nanoda) | ❌ 1.045× |
| tutorial/047_inductBadNonSort2 | 12.879 ms | 9.851 ms (nanoda) | ❌ 1.307× | 2.629 MiB | 2.793 MiB (nanoda) | ✅ 0.941× |
| tutorial/040_prodType | 18.018 ms | 13.796 ms (nanoda) | ❌ 1.306× | 3.254 MiB | 2.742 MiB (nanoda) | ❌ 1.187× |
| tutorial/109_unitEta2 | 9.807 ms | 7.625 ms (nanoda) | ❌ 1.286× | 3.504 MiB | 2.641 MiB (nanoda) | ❌ 1.327× |
| tutorial/117_reflOccLeft | 13.027 ms | 10.130 ms (con-ron) | ❌ 1.286× | 3.129 MiB | 2.957 MiB (nanoda) | ❌ 1.058× |
| tutorial/094_projProp6 | 14.189 ms | 11.058 ms (nanoda) | ❌ 1.283× | 3.254 MiB | 3.008 MiB (nanoda) | ❌ 1.082× |
| tutorial/022_imax1 | 10.517 ms | 8.198 ms (nanoda) | ❌ 1.283× | 2.754 MiB | 2.641 MiB (nanoda) | ❌ 1.043× |
| tutorial/031_peano2 | 23.087 ms | 18.038 ms (nanoda) | ❌ 1.280× | 3.254 MiB | 2.641 MiB (nanoda) | ❌ 1.232× |
| tutorial/077_sortElimProp2Rec | 18.734 ms | 14.887 ms (nano-lean) | ❌ 1.258× | 3.504 MiB | 2.766 MiB (nanoda) | ❌ 1.267× |
| tutorial/021_levelComp5 | 9.902 ms | 7.932 ms (nanoda) | ❌ 1.248× | 2.629 MiB | 2.742 MiB (nanoda) | ✅ 0.959× |
| tutorial/131_quotIndReduction | 11.950 ms | 9.623 ms (nanoda) | ❌ 1.242× | 3.504 MiB | 2.891 MiB (nanoda) | ❌ 1.212× |
| tutorial/120_reduceCtorParamRefl2.mk | 9.691 ms | 7.904 ms (nanoda) | ❌ 1.226× | 3.254 MiB | 2.742 MiB (nanoda) | ❌ 1.187× |
| tutorial/106_proofIrrelevanceWhnf | 8.994 ms | 7.480 ms (nanoda) | ❌ 1.202× | 3.254 MiB | 2.742 MiB (nanoda) | ❌ 1.187× |
| tutorial/046_inductBadNonSort | 17.749 ms | 14.795 ms (nanoda) | ❌ 1.200× | 2.754 MiB | 2.957 MiB (nanoda) | ✅ 0.931× |
| tutorial/127_quotIndType | 12.971 ms | 10.821 ms (nanoda) | ❌ 1.199× | 3.379 MiB | 2.793 MiB (nanoda) | ❌ 1.210× |
| tutorial/012_nonPropThm | 10.602 ms | 8.868 ms (nanoda) | ❌ 1.195× | 2.629 MiB | 2.895 MiB (nanoda) | ✅ 0.908× |
| tutorial/049_inductTooFewParams | 14.909 ms | 12.495 ms (nano-lean) | ❌ 1.193× | 2.379 MiB | 2.793 MiB (nanoda) | ✅ 0.852× |
| tutorial/020_levelComp4 | 10.087 ms | 8.477 ms (nanoda) | ❌ 1.190× | 2.629 MiB | 2.762 MiB (nanoda) | ✅ 0.952× |
| tutorial/034_letTypeDep | 54.507 ms | 45.988 ms (lean4lean) | ❌ 1.185× | 3.004 MiB | 2.820 MiB (nanoda) | ❌ 1.065× |
| tutorial/030_peano1 | 10.953 ms | 9.337 ms (nanoda) | ❌ 1.173× | 3.254 MiB | 2.641 MiB (nanoda) | ❌ 1.232× |
| tutorial/134_dup_ctor_def | 9.294 ms | 7.949 ms (nanoda) | ❌ 1.169× | 2.629 MiB | 2.668 MiB (nanoda) | ✅ 0.985× |
| tutorial/024_levelMaxComm | 10.236 ms | 8.833 ms (nanoda) | ❌ 1.159× | 2.754 MiB | 2.641 MiB (nanoda) | ❌ 1.043× |
| tutorial/016_levelComp2 | 9.745 ms | 8.416 ms (nanoda) | ❌ 1.158× | 2.504 MiB | 2.660 MiB (nanoda) | ✅ 0.941× |
| tutorial/026_levelMaxIdem | 11.691 ms | 10.119 ms (nano-lean) | ❌ 1.155× | 2.629 MiB | 2.742 MiB (nanoda) | ✅ 0.959× |
| tutorial/072_boolPropRec | 13.624 ms | 11.814 ms (nanoda) | ❌ 1.153× | 3.254 MiB | 2.742 MiB (nanoda) | ❌ 1.187× |
| tutorial/096_projIndexData | 13.284 ms | 11.627 ms (nanoda) | ❌ 1.143× | 3.254 MiB | 2.992 MiB (nanoda) | ❌ 1.087× |
| tutorial/135_dup_rec_def | 8.217 ms | 7.212 ms (nanoda) | ❌ 1.139× | 2.879 MiB | 2.684 MiB (nanoda) | ❌ 1.073× |
| tutorial/051_inductWrongCtorResParams | 10.807 ms | 9.576 ms (nanoda) | ❌ 1.129× | 2.379 MiB | 2.797 MiB (nanoda) | ✅ 0.851× |
| tutorial/074_existsRec | 13.371 ms | 11.893 ms (nanoda) | ❌ 1.124× | 3.254 MiB | 2.641 MiB (nanoda) | ❌ 1.232× |
| tutorial/110_unitEta3 | 10.188 ms | 9.067 ms (nanoda) | ❌ 1.124× | 3.504 MiB | 2.641 MiB (nanoda) | ❌ 1.327× |
| tutorial/060_typeWithTypeFieldPoly | 15.821 ms | 14.120 ms (nanoda) | ❌ 1.120× | 3.004 MiB | 2.641 MiB (nanoda) | ❌ 1.138× |
| tutorial/104_proofIrrelevance | 10.481 ms | 9.422 ms (nanoda) | ❌ 1.112× | 3.254 MiB | 2.867 MiB (nanoda) | ❌ 1.135× |
| tutorial/132_dup_defs | 6.978 ms | 6.339 ms (nanoda) | ❌ 1.101× | 2.629 MiB | 2.762 MiB (nanoda) | ✅ 0.952× |
| tutorial/009_forallSortBad | 10.168 ms | 9.255 ms (nanoda) | ❌ 1.099× | 3.254 MiB | 2.883 MiB (nanoda) | ❌ 1.129× |
| tutorial/090_projProp2 | 14.367 ms | 13.131 ms (nanoda) | ❌ 1.094× | 3.254 MiB | 2.957 MiB (nanoda) | ❌ 1.100× |
| tutorial/087_projOutOfRange | 12.704 ms | 11.633 ms (nano-lean) | ❌ 1.092× | 3.129 MiB | 2.891 MiB (nanoda) | ❌ 1.082× |
| tutorial/018_levelParams | 9.798 ms | 9.048 ms (nanoda) | ❌ 1.083× | 3.129 MiB | 2.766 MiB (nanoda) | ❌ 1.131× |
| tutorial/023_imax2 | 10.496 ms | 9.712 ms (nano-lean) | ❌ 1.081× | 2.879 MiB | 2.641 MiB (nanoda) | ❌ 1.090× |
| tutorial/082_RBTree.id_spec | 12.664 ms | 11.773 ms (nanoda) | ❌ 1.076× | 3.629 MiB | 3.035 MiB (nanoda) | ❌ 1.196× |
| tutorial/007_betaReduction2 | 9.403 ms | 8.810 ms (nano-lean) | ❌ 1.067× | 3.129 MiB | 2.641 MiB (nanoda) | ❌ 1.185× |
| tutorial/063_boolRec | 9.045 ms | 8.574 ms (nanoda) | ❌ 1.055× | 3.379 MiB | 2.801 MiB (nanoda) | ❌ 1.206× |
| tutorial/054_indNeg | 9.879 ms | 9.369 ms (nanoda) | ❌ 1.054× | 2.379 MiB | 2.883 MiB (nanoda) | ✅ 0.825× |
| tutorial/068_punitRec | 12.034 ms | 11.418 ms (nanoda) | ❌ 1.054× | 3.254 MiB | 2.758 MiB (nanoda) | ❌ 1.180× |
| tutorial/125_accRecNoEta | 10.612 ms | 10.131 ms (nanoda) | ❌ 1.047× | 3.504 MiB | 3.074 MiB (nanoda) | ❌ 1.140× |
| tutorial/093_projProp5 | 9.435 ms | 9.048 ms (nanoda) | ❌ 1.043× | 3.254 MiB | 2.742 MiB (nanoda) | ❌ 1.187× |
| tutorial/076_sortElimPropRec | 11.696 ms | 11.411 ms (nano-lean) | ❌ 1.025× | 3.254 MiB | 2.801 MiB (nanoda) | ❌ 1.162× |
| tutorial/065_andRec | 11.415 ms | 11.137 ms (nanoda) | ❌ 1.025× | 3.254 MiB | 2.758 MiB (nanoda) | ❌ 1.180× |
| tutorial/113_indexedStructEta | 10.797 ms | 10.549 ms (nanoda) | ❌ 1.023× | 3.504 MiB | 2.891 MiB (nanoda) | ❌ 1.212× |
| tutorial/010_nonTypeType | 9.436 ms | 9.224 ms (nanoda) | ❌ 1.023× | 2.879 MiB | 2.801 MiB (nanoda) | ❌ 1.028× |
| tutorial/019_tut06_bad01 | 9.191 ms | 9.106 ms (nanoda) | ❌ 1.009× | 2.379 MiB | 2.797 MiB (nanoda) | ✅ 0.851× |
| tutorial/118_reflOccInIndex | 8.108 ms | 8.057 ms (nanoda) | ❌ 1.006× | 3.129 MiB | 2.867 MiB (nanoda) | ❌ 1.091× |
| tutorial/001_basicDef | 9.428 ms | 9.438 ms (nanoda) | ✅ 0.999× | 2.504 MiB | 2.762 MiB (nanoda) | ✅ 0.907× |
| tutorial/121_rTreeRec | 10.654 ms | 10.839 ms (nanoda) | ✅ 0.983× | 3.504 MiB | 2.785 MiB (nanoda) | ❌ 1.258× |
| tutorial/137_dup_rec_def2 | 7.096 ms | 7.238 ms (nanoda) | ✅ 0.980× | 2.629 MiB | 2.883 MiB (nanoda) | ✅ 0.912× |
| tutorial/078_boolRecEqns | 14.778 ms | 15.131 ms (nano-lean) | ✅ 0.977× | 3.379 MiB | 2.922 MiB (nanoda) | ❌ 1.156× |
| tutorial/111_indexedUnitEta | 9.507 ms | 9.736 ms (nanoda) | ✅ 0.976× | 3.504 MiB | 2.809 MiB (nanoda) | ❌ 1.248× |
| tutorial/083_And.right | 10.984 ms | 11.255 ms (nano-lean) | ✅ 0.976× | 3.254 MiB | 2.742 MiB (nanoda) | ❌ 1.187× |
| tutorial/139_DupConCon | 7.051 ms | 7.267 ms (nanoda) | ✅ 0.970× | 2.254 MiB | 2.508 MiB (nanoda) | ✅ 0.899× |
| tutorial/061_typeWithTooHighTypeField.mk | 12.321 ms | 12.772 ms (con-ron) | ✅ 0.965× | 2.379 MiB | 2.895 MiB (nanoda) | ✅ 0.822× |
| tutorial/101_ruleKAcc | 12.225 ms | 12.830 ms (nanoda) | ✅ 0.953× | 3.629 MiB | 2.730 MiB (nanoda) | ❌ 1.329× |
| tutorial/059_typeWithTypeField | 12.965 ms | 13.644 ms (nano-lean) | ✅ 0.950× | 3.004 MiB | 2.766 MiB (nanoda) | ❌ 1.086× |
| tutorial/133_dup_ind_def | 8.842 ms | 9.396 ms (nano-lean) | ✅ 0.941× | 2.629 MiB | 2.664 MiB (nanoda) | ✅ 0.987× |
| tutorial/123_accRecType | 9.665 ms | 10.274 ms (nanoda) | ✅ 0.941× | 3.379 MiB | 2.641 MiB (nanoda) | ❌ 1.280× |
| tutorial/105_proofIrrelevanceBad | 11.852 ms | 12.635 ms (nano-lean) | ✅ 0.938× | 3.504 MiB | 2.895 MiB (nanoda) | ❌ 1.211× |
| tutorial/097_projIndexData2 | 10.255 ms | 10.980 ms (nanoda) | ✅ 0.934× | 3.254 MiB | 3.082 MiB (nanoda) | ❌ 1.056× |
| tutorial/089_projProp1 | 9.334 ms | 10.062 ms (nanoda) | ✅ 0.928× | 3.254 MiB | 2.742 MiB (nanoda) | ❌ 1.187× |
| tutorial/102_aNatLit | 9.281 ms | 10.014 ms (nanoda) | ✅ 0.927× | 3.129 MiB | 2.762 MiB (nanoda) | ❌ 1.133× |
| tutorial/116_funEtaBad | 9.023 ms | 9.751 ms (nanoda) | ✅ 0.925× | 3.379 MiB | 2.867 MiB (nanoda) | ❌ 1.178× |
| tutorial/124_accRecReduction | 7.345 ms | 8.023 ms (nanoda) | ✅ 0.916× | 3.379 MiB | 2.762 MiB (nanoda) | ❌ 1.223× |
| tutorial/013_thmProof | 10.601 ms | 11.645 ms (nanoda) | ✅ 0.910× | 3.129 MiB | 2.855 MiB (nanoda) | ❌ 1.096× |
| tutorial/085_PProd.snd | 9.241 ms | 10.155 ms (nanoda) | ✅ 0.910× | 3.254 MiB | 2.801 MiB (nanoda) | ❌ 1.162× |
| tutorial/088_projNotStruct | 11.468 ms | 12.622 ms (nanoda) | ✅ 0.909× | 3.254 MiB | 2.949 MiB (nanoda) | ❌ 1.103× |
| tutorial/014_selfProof | 9.376 ms | 10.346 ms (nanoda) | ✅ 0.906× | 2.879 MiB | 2.766 MiB (nanoda) | ❌ 1.041× |
| tutorial/136_misnamed_rec_user | 7.959 ms | 8.791 ms (nanoda) | ✅ 0.905× | 2.379 MiB | 2.949 MiB (nanoda) | ✅ 0.807× |
| tutorial/108_unitEta1 | 8.911 ms | 9.911 ms (nanoda) | ✅ 0.899× | 3.504 MiB | 2.797 MiB (nanoda) | ❌ 1.253× |
| tutorial/003_arrowType | 8.642 ms | 9.616 ms (nanoda) | ✅ 0.899× | 2.754 MiB | 2.762 MiB (nanoda) | ✅ 0.997× |
| tutorial/006_betaReduction | 8.926 ms | 9.939 ms (nanoda) | ✅ 0.898× | 3.129 MiB | 2.758 MiB (nanoda) | ❌ 1.135× |
| tutorial/025_levelMaxAssoc | 10.389 ms | 11.636 ms (nanoda) | ✅ 0.893× | 2.754 MiB | 2.785 MiB (nanoda) | ✅ 0.989× |
| tutorial/056_reduceCtorType.mk | 9.804 ms | 11.104 ms (nanoda) | ✅ 0.883× | 3.004 MiB | 2.887 MiB (nanoda) | ❌ 1.041× |
| tutorial/017_levelComp3 | 9.197 ms | 10.418 ms (nanoda) | ✅ 0.883× | 2.504 MiB | 2.641 MiB (nanoda) | ✅ 0.948× |
| tutorial/130_quotLiftReduction | 8.133 ms | 9.238 ms (nanoda) | ✅ 0.880× | 3.254 MiB | 2.789 MiB (nanoda) | ❌ 1.167× |
| tutorial/119_reduceCtorParamRefl.mk | 10.604 ms | 12.156 ms (nano-lean) | ✅ 0.872× | 3.379 MiB | 2.742 MiB (nanoda) | ❌ 1.232× |
| tutorial/107_proofIrrelevanceUnderBinder | 8.338 ms | 9.576 ms (nanoda) | ✅ 0.871× | 3.379 MiB | 2.641 MiB (nanoda) | ❌ 1.280× |
| tutorial/045_rbTreeDef | 11.230 ms | 12.903 ms (nanoda) | ✅ 0.870× | 3.379 MiB | 2.762 MiB (nanoda) | ❌ 1.223× |
| tutorial/075_typeSingletonRecReduction | 9.034 ms | 10.437 ms (nanoda) | ✅ 0.866× | 3.504 MiB | 2.801 MiB (nanoda) | ❌ 1.251× |
| tutorial/112_structEta | 7.684 ms | 8.976 ms (nanoda) | ✅ 0.856× | 3.379 MiB | 2.641 MiB (nanoda) | ❌ 1.280× |
| tutorial/052_inductWrongCtorResLevel | 8.188 ms | 9.574 ms (nanoda) | ✅ 0.855× | 2.379 MiB | 2.797 MiB (nanoda) | ✅ 0.851× |
| tutorial/084_Prod.snd | 9.798 ms | 11.783 ms (nanoda) | ✅ 0.832× | 3.254 MiB | 2.766 MiB (nanoda) | ❌ 1.177× |
| tutorial/057_indNegReducible | 7.635 ms | 9.400 ms (con-ron) | ✅ 0.812× | 2.754 MiB | 2.895 MiB (nanoda) | ✅ 0.951× |
| tutorial/028_inferVar | 11.253 ms | 13.990 ms (nanoda) | ✅ 0.804× | 2.754 MiB | 2.867 MiB (nanoda) | ✅ 0.960× |
| tutorial/128_quotLiftType | 8.154 ms | 10.140 ms (nanoda) | ✅ 0.804× | 3.379 MiB | 2.641 MiB (nanoda) | ❌ 1.280× |
| tutorial/008_forallSortWhnf | 10.214 ms | 12.845 ms (nanoda) | ✅ 0.795× | 3.129 MiB | 2.766 MiB (nanoda) | ❌ 1.131× |
| tutorial/005_constType | 8.582 ms | 10.828 ms (nanoda) | ✅ 0.793× | 2.754 MiB | 2.641 MiB (nanoda) | ❌ 1.043× |
| tutorial/098_projRed | 11.105 ms | 14.229 ms (nanoda) | ✅ 0.780× | 3.504 MiB | 2.992 MiB (nanoda) | ❌ 1.171× |
| tutorial/035_letRed | 12.804 ms | 16.604 ms (nanoda) | ✅ 0.771× | 2.754 MiB | 2.648 MiB (nanoda) | ❌ 1.040× |
| tutorial/140_falseFromUnsafe | 9.271 ms | 12.452 ms (nano-lean) | ✅ 0.745× | 3.129 MiB | 9.840 MiB (nano-lean) | ✅ 0.318× |
| tutorial/050_inductWrongCtorParams | 8.721 ms | 11.810 ms (nanoda) | ✅ 0.738× | 2.504 MiB | 2.895 MiB (nanoda) | ✅ 0.865× |
| tutorial/099_ruleK | 10.009 ms | 13.632 ms (nano-lean) | ✅ 0.734× | 3.629 MiB | 2.867 MiB (nanoda) | ❌ 1.266× |
| tutorial/079_prodRecEqns | 10.332 ms | 14.614 ms (nanoda) | ✅ 0.707× | 3.379 MiB | 2.914 MiB (nanoda) | ❌ 1.160× |
| tutorial/029_defEqLambda | 8.743 ms | 12.671 ms (nano-lean) | ✅ 0.690× | 3.004 MiB | 2.641 MiB (nanoda) | ❌ 1.138× |
| tutorial/048_inductLevelParam | 11.551 ms | 16.897 ms (nanoda) | ✅ 0.684× | 2.379 MiB | 2.742 MiB (nanoda) | ✅ 0.868× |
| tutorial/015_levelComp1 | 6.811 ms | 9.970 ms (nano-lean) | ✅ 0.683× | 2.504 MiB | 2.742 MiB (nanoda) | ✅ 0.913× |
| tutorial/086_PSigma.snd | 10.689 ms | 15.755 ms (nano-lean) | ✅ 0.678× | 3.504 MiB | 2.766 MiB (nanoda) | ❌ 1.267× |
| tutorial/103_natLitEq | 8.845 ms | 13.811 ms (nano-lean) | ✅ 0.640× | 3.379 MiB | 2.816 MiB (nanoda) | ❌ 1.200× |
| tutorial/114_funEta | 8.684 ms | 13.606 ms (nano-lean) | ✅ 0.638× | 3.254 MiB | 2.660 MiB (nanoda) | ❌ 1.223× |
| tutorial/141_falseFromPartial | 8.352 ms | 13.183 ms (nano-lean) | ✅ 0.634× | 3.129 MiB | 9.781 MiB (nano-lean) | ✅ 0.320× |
| tutorial/095_projDataIndexRec | 9.818 ms | 16.378 ms (nano-lean) | ✅ 0.599× | 3.504 MiB | 2.980 MiB (nanoda) | ❌ 1.176× |
| tutorial/036_empty | 11.341 ms | 20.194 ms (nano-lean) | ✅ 0.562× | 3.004 MiB | 2.730 MiB (nanoda) | ❌ 1.100× |
| tutorial/058_predWithTypeField | 13.575 ms | 30.354 ms (con-leche) | ✅ 0.447× | 3.004 MiB | 2.797 MiB (nanoda) | ❌ 1.074× |
| tutorial/041_pprodType | 12.300 ms | 31.594 ms (nanoda) | ✅ 0.389× | 3.254 MiB | 2.742 MiB (nanoda) | ❌ 1.187× |
| tutorial/037_boolType | 11.526 ms | 30.117 ms (nanoda) | ✅ 0.383× | 3.004 MiB | 2.789 MiB (nanoda) | ❌ 1.077× |
| tutorial/033_letType | 11.795 ms | 48.310 ms (lean4lean) | ✅ 0.244× | 2.754 MiB | 2.641 MiB (nanoda) | ❌ 1.043× |

## other

| 分野/name | AITP time | min time | AITP比 | AITP RSS | min RSS | AITP比 |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: |
| other/orphan-ctor | 67.738 ms | 37.105 ms (nano-lean) | ❌ 1.826× | 2.254 MiB | 2.641 MiB (nanoda) | ✅ 0.854× |
| other/sparse-name-index | 64.946 ms | 47.749 ms (nano-lean) | ❌ 1.360× | 2.504 MiB | 9.668 MiB (nano-lean) | ✅ 0.259× |
| other/nat-lit-ble | 41.818 ms | 31.048 ms (nanoda) | ❌ 1.347× | 3.504 MiB | 2.867 MiB (nanoda) | ❌ 1.222× |
| other/level-index-out-of-order | 41.309 ms | 43.567 ms (nano-lean) | ✅ 0.948× | 2.504 MiB | 9.730 MiB (nano-lean) | ✅ 0.257× |
| other/extra-rec | 36.255 ms | 40.379 ms (nanoda) | ✅ 0.898× | 2.379 MiB | 3.012 MiB (nanoda) | ✅ 0.790× |
| other/inductive-undeclared-universe | 37.169 ms | 45.027 ms (nanoda) | ✅ 0.825× | 2.629 MiB | 2.891 MiB (nanoda) | ✅ 0.909× |
| other/nat-lit-add | 48.281 ms | 59.665 ms (nano-lean) | ✅ 0.809× | 3.504 MiB | 2.926 MiB (nanoda) | ❌ 1.198× |
| other/nat-lit-sub | 39.260 ms | 52.953 ms (nano-lean) | ✅ 0.741× | 3.504 MiB | 2.801 MiB (nanoda) | ❌ 1.251× |
| other/nat-lit-add-bad | 22.908 ms | 35.926 ms (nano-lean) | ✅ 0.638× | 3.754 MiB | 2.891 MiB (nanoda) | ❌ 1.299× |
| other/proj-of-prop | 52.417 ms | 95.954 ms (nanoda) | ✅ 0.546× | 3.504 MiB | 2.828 MiB (nanoda) | ❌ 1.239× |

## perf

| 分野/name | AITP time | min time | AITP比 | AITP RSS | min RSS | AITP比 |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: |
| perf/proj-lazy-struct | 40.800 ms | 13.632 ms (nanoda) | ❌ 2.993× | 3.629 MiB | 2.785 MiB (nanoda) | ❌ 1.303× |
| perf/args-before-unfold | 55.792 ms | 22.124 ms (nanoda) | ❌ 2.522× | 5.004 MiB | 3.617 MiB (nanoda) | ❌ 1.383× |
| perf/proj-cheap-struct | 44.335 ms | 18.232 ms (nanoda) | ❌ 2.432× | 3.629 MiB | 3.117 MiB (nanoda) | ❌ 1.164× |
| perf/discarded-argument-match | 139.450 ms | 75.236 ms (nano-lean) | ❌ 1.854× | 3.754 MiB | 4.133 MiB (nanoda) | ✅ 0.908× |
| perf/proj-stuck-struct | 55.278 ms | 29.864 ms (nano-lean) | ❌ 1.851× | 3.629 MiB | 2.922 MiB (nanoda) | ❌ 1.242× |
| perf/loop-unfolded-once | 109.698 ms | 69.421 ms (nano-lean) | ❌ 1.580× | 14.555 MiB | 11.672 MiB (nanoda) | ❌ 1.247× |
| perf/shift-cascade | 41.628 ms | 28.739 ms (nanoda) | ❌ 1.448× | 4.754 MiB | 4.051 MiB (nanoda) | ❌ 1.174× |
| perf/church-numerals | 66.370 ms | 46.859 ms (nano-lean) | ❌ 1.416× | 6.879 MiB | 10.117 MiB (nanoda) | ✅ 0.680× |
| perf/grind-field-kernel-cancel | 888.355 ms | 643.236 ms (nano-lean) | ❌ 1.381× | 58.188 MiB | 190.613 MiB (slean) | ✅ 0.305× |
| perf/folded-constant-last | 152.058 ms | 112.162 ms (nano-lean) | ❌ 1.356× | 5.379 MiB | 4.016 MiB (nanoda) | ❌ 1.339× |
| perf/folded-constant-first | 86.956 ms | 64.297 ms (nanoda) | ❌ 1.352× | 5.379 MiB | 4.160 MiB (nanoda) | ❌ 1.293× |
| perf/app-lam | 108.313 ms | 80.244 ms (nano-lean) | ❌ 1.350× | 16.461 MiB | 33.164 MiB (slean) | ✅ 0.496× |
| perf/shared-subterm | 44.196 ms | 36.580 ms (nano-lean) | ❌ 1.208× | 6.879 MiB | 5.668 MiB (nanoda) | ❌ 1.214× |
| perf/unroll-versus-evaluate | 62.893 ms | 53.631 ms (nanoda) | ❌ 1.173× | 4.504 MiB | 3.176 MiB (nanoda) | ❌ 1.418× |
| perf/prop-struct-projections | 55.716 ms | 47.983 ms (nano-lean) | ❌ 1.161× | 6.129 MiB | 4.602 MiB (nanoda) | ❌ 1.332× |
| perf/ite-taken-branch | 96.950 ms | 91.537 ms (nano-lean) | ❌ 1.059× | 15.129 MiB | 74.531 MiB (slean) | ✅ 0.203× |
| perf/identical-nesting | 34.044 ms | 32.611 ms (nano-lean) | ❌ 1.044× | 3.254 MiB | 2.762 MiB (nanoda) | ❌ 1.178× |
| perf/fueled-chain | 148.137 ms | 155.040 ms (nanoda) | ✅ 0.955× | 7.004 MiB | 6.293 MiB (nanoda) | ❌ 1.113× |
| perf/irrelevance-refutes | 31.444 ms | 33.359 ms (nano-lean) | ✅ 0.943× | 3.504 MiB | 2.766 MiB (nanoda) | ❌ 1.267× |
| perf/grind-ring-5 | 407.614 ms | 433.726 ms (nano-lean) | ✅ 0.940× | 46.230 MiB | 90.715 MiB (slean) | ✅ 0.510× |
| perf/proj-app-lazy-delta | 38.703 ms | 41.489 ms (nano-lean) | ✅ 0.933× | 3.754 MiB | 21.273 MiB (nano-lean) | ✅ 0.176× |
| perf/beta-ladder | 75.879 ms | 87.416 ms (nano-lean) | ✅ 0.868× | 12.129 MiB | 24.402 MiB (slean) | ✅ 0.497× |
| perf/loop-unfolded-once-bad | 80.789 ms | 100.647 ms (nano-lean) | ✅ 0.803× | 14.535 MiB | 14.465 MiB (nanoda) | ❌ 1.005× |
| perf/proj-applied-struct | 33.142 ms | 42.127 ms (nano-lean) | ✅ 0.787× | 3.754 MiB | 23.211 MiB (slean) | ✅ 0.162× |
| perf/irrelevance-before-evaluation | 28.991 ms | 38.519 ms (nano-lean) | ✅ 0.753× | 3.754 MiB | 2.660 MiB (nanoda) | ❌ 1.411× |
| perf/let-ladder | 49.671 ms | 67.979 ms (nano-lean) | ✅ 0.731× | 9.754 MiB | 21.906 MiB (slean) | ✅ 0.445× |
| perf/repeated-subproblem | 20.069 ms | 27.518 ms (nanoda) | ✅ 0.729× | 3.629 MiB | 2.801 MiB (nanoda) | ❌ 1.296× |
| perf/short-circuit-and | 109.887 ms | 151.381 ms (nano-lean) | ✅ 0.726× | 14.234 MiB | 148.875 MiB (nano-lean) | ✅ 0.096× |
| perf/ite-taken-branch-bad | 351.845 ms | 532.540 ms (nano-lean) | ✅ 0.661× | 43.051 MiB | 96.855 MiB (lean4lean) | ✅ 0.444× |
| perf/let-fold | 40.159 ms | 61.498 ms (nano-lean) | ✅ 0.653× | 4.004 MiB | 37.375 MiB (slean) | ✅ 0.107× |
| perf/refute-cheap-last | 19.944 ms | 31.401 ms (nanoda) | ✅ 0.635× | 3.879 MiB | 3.383 MiB (nanoda) | ❌ 1.147× |
| perf/short-circuit-and-bad | 654.233 ms | 1267.966 ms (nano-lean) | ✅ 0.516× | 109.035 MiB | 243.609 MiB (slean) | ✅ 0.448× |
| perf/magma-list-deep-n21 | 50.246 ms | 105.846 ms (gruszka) | ✅ 0.475× | 8.977 MiB | 58.137 MiB (slean) | ✅ 0.154× |
| perf/gf3-matrix-product | 987.829 ms | 2343.327 ms (gruszka) | ✅ 0.422× | 17.926 MiB | 306.465 MiB (gruszka) | ✅ 0.058× |
| perf/refute-cheap-first | 13.559 ms | 36.207 ms (nanoda) | ✅ 0.374× | 3.879 MiB | 3.020 MiB (nanoda) | ❌ 1.285× |
| perf/discarded-argument | 30.432 ms | 81.953 ms (con-leche) | ✅ 0.371× | 3.629 MiB | 3.141 MiB (nanoda) | ❌ 1.155× |
| perf/unfold-before-literal | 22.735 ms | 71.032 ms (gruszka) | ✅ 0.320× | 3.629 MiB | 110.574 MiB (gruszka) | ✅ 0.033× |
| perf/magma-list-deep-n36 | 231.565 ms | 809.788 ms (gruszka) | ✅ 0.286× | 11.918 MiB | 148.910 MiB (slean) | ✅ 0.080× |
| perf/proj-applied-struct-arg-bad | 213.817 ms | 1267.980 ms (lean4lean) | ✅ 0.169× | 34.852 MiB | 234.031 MiB (lean4lean) | ✅ 0.149× |
| perf/magma-list-pair-n7 | 69.492 ms | 450.343 ms (slean) | ✅ 0.154× | 7.879 MiB | 67.492 MiB (slean) | ✅ 0.117× |
| perf/proj-applied-struct-bad | 178.103 ms | 1167.469 ms (lean4lean) | ✅ 0.153× | 34.969 MiB | 234.414 MiB (lean4lean) | ✅ 0.149× |
| perf/unfold-before-literal-bad | 52.428 ms | 1095.635 ms (lean4lean) | ✅ 0.048× | 7.879 MiB | 232.984 MiB (lean4lean) | ✅ 0.034× |
| perf/magma-list-pair-n21 | 183.910 ms | 7933.463 ms (slean) | ✅ 0.023× | 15.695 MiB | 624.918 MiB (slean) | ✅ 0.025× |
| perf/unfold-before-literal-fallback | 57.397 ms | 2856.977 ms (nano-lean) | ✅ 0.020× | 9.629 MiB | 1190.055 MiB (gruszka) | ✅ 0.008× |
