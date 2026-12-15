# Arena の時間と最大 RSS

[2026-12-15 の同一機での計測](2026-12-15-arena-latest-comparison.md)を使用。AITP は 2026-12-15 の再計測（同一機上の他プロセスが約7コアを使用する高負荷込み）、外部チェッカーは 2026-12-14 計測。AITP比は **AITP ÷ 他チェッカーの最小値**。✅ は AITP の方が小さく、❌ は大きい。＝ は同値。判定には丸め前の値を使う。

各行の全ケースに正解した外部チェッカーから、時間と RSS の最小値を別々に選んだ。AITP の4スレッド版は比較対象外。分野別の時間は経過時間の合計、RSS はピークの最大値。各ケースの計測は1回。

[生データ](raw/arena-local-latest.json)から `python3 scripts/arena-table.py > profiling/arena-table.md` で再生成できる。

## 集計と大規模ケース

| 分野/name | AITP time | min time | AITP比 | AITP RSS | min RSS | AITP比 |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: |
| 全体（242件） | 19.984 s | 43.310 s (gruszka) | ✅ 0.461× | 534.508 MiB | 1048.566 MiB (gruszka) | ✅ 0.510× |
| 小規模（237件） | 10.184 s | 30.640 s (gruszka) | ✅ 0.332× | 112.395 MiB | 1048.566 MiB (gruszka) | ✅ 0.107× |
| 大規模（5件） | 9.801 s | 12.670 s (gruszka) | ✅ 0.774× | 534.508 MiB | 668.969 MiB (gruszka) | ✅ 0.799× |
| bugs（41件） | 1.412 s | 0.564 s (nanoda) | ❌ 2.506× | 6.129 MiB | 4.289 MiB (nanoda) | ❌ 1.429× |
| corner-cases（1件） | 29.497 ms | 10.733 ms (nanoda) | ❌ 2.748× | 3.254 MiB | 2.871 MiB (nanoda) | ❌ 1.133× |
| other（10件） | 224.154 ms | 209.910 ms (slean) | ❌ 1.068× | 3.879 MiB | 6.457 MiB (gruszka) | ✅ 0.601× |
| perf（44件） | 5.595 s | 24.533 s (gruszka) | ✅ 0.228× | 112.395 MiB | 1048.566 MiB (gruszka) | ✅ 0.107× |
| tutorial（141件） | 2.922 s | 1.782 s (nano-lean) | ❌ 1.640× | 3.754 MiB | 6.496 MiB (nano-lean) | ✅ 0.578× |
| cedar | 4.807 s | 5.830 s (gruszka) | ✅ 0.825× | 534.508 MiB | 450.152 MiB (gruszka) | ❌ 1.187× |
| init-prelude | 122.987 ms | 37.647 ms (slean) | ❌ 3.267× | 11.504 MiB | 8.000 MiB (nanoda) | ❌ 1.438× |
| init | 1.847 s | 1.795 s (gruszka) | ❌ 1.029× | 287.422 MiB | 229.602 MiB (gruszka) | ❌ 1.252× |
| reachability | 743.947 ms | 1914.895 ms (gruszka) | ✅ 0.389× | 92.020 MiB | 386.594 MiB (slean) | ✅ 0.238× |
| std | 2.280 s | 3.077 s (gruszka) | ✅ 0.741× | 384.000 MiB | 338.574 MiB (gruszka) | ❌ 1.134× |

## bugs

| 分野/name | AITP time | min time | AITP比 | AITP RSS | min RSS | AITP比 |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: |
| bugs/closure-level-subst | 126.857 ms | 13.846 ms (nano-lean) | ❌ 9.162× | 3.504 MiB | 2.895 MiB (nanoda) | ❌ 1.211× |
| bugs/const-level-arity | 52.950 ms | 10.253 ms (nanoda) | ❌ 5.164× | 3.379 MiB | 2.867 MiB (nanoda) | ❌ 1.178× |
| bugs/constlevels | 28.967 ms | 11.296 ms (nanoda) | ❌ 2.564× | 3.754 MiB | 2.793 MiB (nanoda) | ❌ 1.344× |
| bugs/ctor-num-fields | 34.111 ms | 11.251 ms (nanoda) | ❌ 3.032× | 3.754 MiB | 3.082 MiB (nanoda) | ❌ 1.218× |
| bugs/eta-ctor-alias | 52.673 ms | 10.740 ms (nanoda) | ❌ 4.904× | 3.754 MiB | 2.895 MiB (nanoda) | ❌ 1.297× |
| bugs/inductive-forged-all | 52.274 ms | 10.337 ms (nanoda) | ❌ 5.057× | 3.379 MiB | 2.535 MiB (nanoda) | ❌ 1.333× |
| bugs/inductive-split-all | 31.171 ms | 12.394 ms (nanoda) | ❌ 2.515× | 3.379 MiB | 2.551 MiB (nanoda) | ❌ 1.325× |
| bugs/k-rec-conv | 39.315 ms | 12.567 ms (nanoda) | ❌ 3.128× | 3.754 MiB | 2.793 MiB (nanoda) | ❌ 1.344× |
| bugs/large-elim-param | 116.414 ms | 12.488 ms (nanoda) | ❌ 9.322× | 3.379 MiB | 2.887 MiB (nanoda) | ❌ 1.171× |
| bugs/large-elim-prop-bool | 48.978 ms | 12.732 ms (nanoda) | ❌ 3.847× | 3.754 MiB | 2.977 MiB (nanoda) | ❌ 1.261× |
| bugs/level-imax-leq | 46.664 ms | 12.892 ms (nanoda) | ❌ 3.620× | 2.754 MiB | 2.895 MiB (nanoda) | ✅ 0.951× |
| bugs/level-imax-normalization | 17.446 ms | 12.594 ms (nanoda) | ❌ 1.385× | 3.629 MiB | 2.812 MiB (nanoda) | ❌ 1.290× |
| bugs/loose-bvar-value | 26.143 ms | 12.569 ms (nanoda) | ❌ 2.080× | 3.004 MiB | 2.820 MiB (nanoda) | ❌ 1.065× |
| bugs/nat-log2-not-native-bad | 25.383 ms | 12.436 ms (nanoda) | ❌ 2.041× | 4.004 MiB | 2.934 MiB (nanoda) | ❌ 1.365× |
| bugs/nat-log2-not-native | 20.821 ms | 12.276 ms (nanoda) | ❌ 1.696× | 3.754 MiB | 2.766 MiB (nanoda) | ❌ 1.357× |
| bugs/nat-rec-k-lie | 27.116 ms | 13.048 ms (nanoda) | ❌ 2.078× | 3.379 MiB | 2.742 MiB (nanoda) | ❌ 1.232× |
| bugs/nat-rec-rules | 17.676 ms | 11.987 ms (nanoda) | ❌ 1.475× | 2.754 MiB | 2.895 MiB (nanoda) | ✅ 0.951× |
| bugs/nat-shift-huge | 35.619 ms | 18.735 ms (nanoda) | ❌ 1.901× | 4.254 MiB | 3.492 MiB (nanoda) | ❌ 1.218× |
| bugs/nested-name-capture | 27.088 ms | 16.162 ms (nanoda) | ❌ 1.676× | 3.629 MiB | 2.910 MiB (nanoda) | ❌ 1.247× |
| bugs/nested-rec-hijack | 28.747 ms | 11.903 ms (nanoda) | ❌ 2.415× | 3.504 MiB | 2.742 MiB (nanoda) | ❌ 1.278× |
| bugs/nested-rec-rule-nfields | 16.720 ms | 15.979 ms (nano-lean) | ❌ 1.046× | 3.629 MiB | 3.039 MiB (nanoda) | ❌ 1.194× |
| bugs/nested-unused-param | 19.357 ms | 14.110 ms (nanoda) | ❌ 1.372× | 3.754 MiB | 3.078 MiB (nanoda) | ❌ 1.220× |
| bugs/open-term-cache-context | 17.853 ms | 11.569 ms (nanoda) | ❌ 1.543× | 3.379 MiB | 2.809 MiB (nanoda) | ❌ 1.203× |
| bugs/orphan-rec | 25.463 ms | 11.153 ms (nanoda) | ❌ 2.283× | 2.504 MiB | 2.551 MiB (nanoda) | ✅ 0.982× |
| bugs/pi-closure-context | 33.526 ms | 12.610 ms (nanoda) | ❌ 2.659× | 3.504 MiB | 2.734 MiB (nanoda) | ❌ 1.281× |
| bugs/proj-non-structure | 19.606 ms | 11.423 ms (nanoda) | ❌ 1.716× | 3.379 MiB | 2.793 MiB (nanoda) | ❌ 1.210× |
| bugs/proj-of-imax-prop | 31.868 ms | 11.631 ms (nanoda) | ❌ 2.740× | 3.754 MiB | 2.883 MiB (nanoda) | ❌ 1.302× |
| bugs/proj-of-param-prop | 28.756 ms | 12.580 ms (nanoda) | ❌ 2.286× | 3.379 MiB | 2.797 MiB (nanoda) | ❌ 1.208× |
| bugs/proj-of-stuck-prop | 31.044 ms | 18.467 ms (nano-lean) | ❌ 1.681× | 4.254 MiB | 3.520 MiB (nanoda) | ❌ 1.209× |
| bugs/proj-of-subst-prop | 31.418 ms | 17.717 ms (nanoda) | ❌ 1.773× | 4.254 MiB | 3.766 MiB (nanoda) | ❌ 1.130× |
| bugs/quot-bad-type | 27.839 ms | 12.217 ms (nanoda) | ❌ 2.279× | 3.379 MiB | 2.891 MiB (nanoda) | ❌ 1.169× |
| bugs/rec-k-lie | 17.869 ms | 11.953 ms (nanoda) | ❌ 1.495× | 3.129 MiB | 2.887 MiB (nanoda) | ❌ 1.084× |
| bugs/rec-missing-ih | 43.820 ms | 15.401 ms (nano-lean) | ❌ 2.845× | 4.379 MiB | 3.645 MiB (nanoda) | ❌ 1.202× |
| bugs/rec-of-subst-prop | 24.107 ms | 15.685 ms (nano-lean) | ❌ 1.537× | 4.254 MiB | 3.645 MiB (nanoda) | ❌ 1.167× |
| bugs/rec-rule-proof-irrel-nested | 25.136 ms | 13.111 ms (nanoda) | ❌ 1.917× | 3.629 MiB | 2.926 MiB (nanoda) | ❌ 1.240× |
| bugs/rec-rule-proof-irrel | 28.104 ms | 12.456 ms (nano-lean) | ❌ 2.256× | 3.754 MiB | 3.016 MiB (nanoda) | ❌ 1.245× |
| bugs/rec-rule-wrong-arg | 17.502 ms | 12.459 ms (nanoda) | ❌ 1.405× | 3.629 MiB | 2.984 MiB (nanoda) | ❌ 1.216× |
| bugs/rec-type-proof-irrel | 18.859 ms | 13.700 ms (nanoda) | ❌ 1.377× | 3.629 MiB | 2.855 MiB (nanoda) | ❌ 1.271× |
| bugs/str-lit-utf8-bad | 49.370 ms | 19.207 ms (nano-lean) | ❌ 2.570× | 6.129 MiB | 4.289 MiB (nanoda) | ❌ 1.429× |
| bugs/str-lit-utf8 | 31.685 ms | 17.278 ms (nano-lean) | ❌ 1.834× | 5.004 MiB | 4.141 MiB (nanoda) | ❌ 1.208× |
| bugs/unit-rec-rule | 15.955 ms | 11.450 ms (nanoda) | ❌ 1.394× | 3.129 MiB | 2.941 MiB (nanoda) | ❌ 1.064× |

## corner-cases

| 分野/name | AITP time | min time | AITP比 | AITP RSS | min RSS | AITP比 |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: |
| corner-cases/proof-param-ok | 29.497 ms | 10.733 ms (nanoda) | ❌ 2.748× | 3.254 MiB | 2.871 MiB (nanoda) | ❌ 1.133× |

## other

| 分野/name | AITP time | min time | AITP比 | AITP RSS | min RSS | AITP比 |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: |
| other/extra-rec | 19.622 ms | 9.802 ms (nanoda) | ❌ 2.002× | 2.504 MiB | 3.016 MiB (nanoda) | ✅ 0.830× |
| other/inductive-undeclared-universe | 18.473 ms | 9.864 ms (nanoda) | ❌ 1.873× | 2.879 MiB | 2.812 MiB (nanoda) | ❌ 1.024× |
| other/level-index-out-of-order | 16.199 ms | 17.347 ms (nano-lean) | ✅ 0.934× | 2.629 MiB | 4.418 MiB (nano-lean) | ✅ 0.595× |
| other/nat-lit-add-bad | 22.381 ms | 11.485 ms (nanoda) | ❌ 1.949× | 3.879 MiB | 2.793 MiB (nanoda) | ❌ 1.389× |
| other/nat-lit-add | 47.034 ms | 11.524 ms (nanoda) | ❌ 4.081× | 3.754 MiB | 2.852 MiB (nanoda) | ❌ 1.316× |
| other/nat-lit-ble | 20.260 ms | 11.672 ms (nanoda) | ❌ 1.736× | 3.629 MiB | 2.887 MiB (nanoda) | ❌ 1.257× |
| other/nat-lit-sub | 24.631 ms | 10.337 ms (nanoda) | ❌ 2.383× | 3.629 MiB | 2.766 MiB (nanoda) | ❌ 1.312× |
| other/orphan-ctor | 17.590 ms | 9.428 ms (nanoda) | ❌ 1.866× | 2.504 MiB | 2.609 MiB (nanoda) | ✅ 0.960× |
| other/proj-of-prop | 16.805 ms | 10.851 ms (nanoda) | ❌ 1.549× | 3.629 MiB | 2.793 MiB (nanoda) | ❌ 1.299× |
| other/sparse-name-index | 21.159 ms | 13.216 ms (nano-lean) | ❌ 1.601× | 2.629 MiB | 4.449 MiB (nano-lean) | ✅ 0.591× |

## perf

| 分野/name | AITP time | min time | AITP比 | AITP RSS | min RSS | AITP比 |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: |
| perf/app-lam | 54.191 ms | 33.419 ms (nano-lean) | ❌ 1.622× | 16.723 MiB | 16.031 MiB (gruszka) | ❌ 1.043× |
| perf/args-before-unfold | 20.712 ms | 13.553 ms (nanoda) | ❌ 1.528× | 5.129 MiB | 3.480 MiB (nanoda) | ❌ 1.474× |
| perf/beta-ladder | 41.829 ms | 29.137 ms (nano-lean) | ❌ 1.436× | 12.254 MiB | 11.133 MiB (gruszka) | ❌ 1.101× |
| perf/church-numerals | 26.905 ms | 25.734 ms (slean) | ❌ 1.046× | 7.129 MiB | 9.633 MiB (nano-lean) | ✅ 0.740× |
| perf/discarded-argument-match | 18.861 ms | 14.961 ms (nano-lean) | ❌ 1.261× | 3.879 MiB | 4.188 MiB (nanoda) | ✅ 0.926× |
| perf/discarded-argument | 15.384 ms | 16.608 ms (nanoda) | ✅ 0.926× | 3.754 MiB | 3.117 MiB (nanoda) | ❌ 1.204× |
| perf/folded-constant-first | 27.343 ms | 17.099 ms (nanoda) | ❌ 1.599× | 5.379 MiB | 4.016 MiB (nanoda) | ❌ 1.339× |
| perf/folded-constant-last | 23.804 ms | 15.795 ms (nanoda) | ❌ 1.507× | 5.379 MiB | 4.016 MiB (nanoda) | ❌ 1.339× |
| perf/fueled-chain | 52.432 ms | 29.814 ms (slean) | ❌ 1.759× | 7.129 MiB | 6.148 MiB (nanoda) | ❌ 1.159× |
| perf/gf3-matrix-product | 776.229 ms | 1130.012 ms (gruszka) | ✅ 0.687× | 17.902 MiB | 181.727 MiB (gruszka) | ✅ 0.099× |
| perf/grind-field-kernel-cancel | 905.900 ms | 727.915 ms (nano-lean) | ❌ 1.245× | 49.273 MiB | 169.203 MiB (slean) | ✅ 0.291× |
| perf/grind-ring-5 | 515.839 ms | 324.450 ms (gruszka) | ❌ 1.590× | 48.500 MiB | 88.004 MiB (slean) | ✅ 0.551× |
| perf/identical-nesting | 19.339 ms | 10.447 ms (nanoda) | ❌ 1.851× | 3.504 MiB | 2.750 MiB (nanoda) | ❌ 1.274× |
| perf/irrelevance-before-evaluation | 20.065 ms | 10.205 ms (nanoda) | ❌ 1.966× | 3.754 MiB | 2.789 MiB (nanoda) | ❌ 1.346× |
| perf/irrelevance-refutes | 20.541 ms | 14.542 ms (nanoda) | ❌ 1.413× | 3.629 MiB | 2.801 MiB (nanoda) | ❌ 1.296× |
| perf/ite-taken-branch-bad | 408.798 ms | 493.561 ms (gruszka) | ✅ 0.828× | 42.227 MiB | 96.855 MiB (lean4lean) | ✅ 0.436× |
| perf/ite-taken-branch | 122.497 ms | 56.540 ms (slean) | ❌ 2.167× | 14.977 MiB | 19.496 MiB (gruszka) | ✅ 0.768× |
| perf/let-fold | 29.774 ms | 18.860 ms (nano-lean) | ❌ 1.579× | 4.129 MiB | 7.742 MiB (gruszka) | ✅ 0.533× |
| perf/let-ladder | 56.770 ms | 26.454 ms (nano-lean) | ❌ 2.146× | 9.879 MiB | 10.422 MiB (gruszka) | ✅ 0.948× |
| perf/loop-unfolded-once-bad | 106.334 ms | 56.351 ms (gruszka) | ❌ 1.887× | 14.980 MiB | 13.348 MiB (nanoda) | ❌ 1.122× |
| perf/loop-unfolded-once | 91.658 ms | 54.505 ms (slean) | ❌ 1.682× | 14.969 MiB | 11.504 MiB (nanoda) | ❌ 1.301× |
| perf/magma-list-deep-n21 | 43.847 ms | 97.028 ms (slean) | ✅ 0.452× | 8.730 MiB | 30.785 MiB (gruszka) | ✅ 0.284× |
| perf/magma-list-deep-n36 | 221.858 ms | 769.573 ms (gruszka) | ✅ 0.288× | 11.898 MiB | 142.848 MiB (slean) | ✅ 0.083× |
| perf/magma-list-pair-n21 | 164.649 ms | 5715.626 ms (gruszka) | ✅ 0.029× | 15.852 MiB | 622.840 MiB (slean) | ✅ 0.025× |
| perf/magma-list-pair-n7 | 44.301 ms | 361.288 ms (slean) | ✅ 0.123× | 8.129 MiB | 62.328 MiB (slean) | ✅ 0.130× |
| perf/proj-app-lazy-delta | 22.052 ms | 15.078 ms (nano-lean) | ❌ 1.463× | 3.879 MiB | 6.496 MiB (gruszka) | ✅ 0.597× |
| perf/proj-applied-struct-arg-bad | 247.770 ms | 1267.980 ms (lean4lean) | ✅ 0.195× | 34.977 MiB | 234.031 MiB (lean4lean) | ✅ 0.149× |
| perf/proj-applied-struct-bad | 252.858 ms | 1167.469 ms (lean4lean) | ✅ 0.217× | 34.977 MiB | 234.414 MiB (lean4lean) | ✅ 0.149× |
| perf/proj-applied-struct | 22.435 ms | 19.021 ms (nano-lean) | ❌ 1.179× | 3.879 MiB | 6.613 MiB (gruszka) | ✅ 0.587× |
| perf/proj-cheap-struct | 22.591 ms | 15.548 ms (nanoda) | ❌ 1.453× | 3.754 MiB | 2.980 MiB (nanoda) | ❌ 1.260× |
| perf/proj-lazy-struct | 16.072 ms | 12.212 ms (nanoda) | ❌ 1.316× | 3.754 MiB | 2.891 MiB (nanoda) | ❌ 1.299× |
| perf/proj-stuck-struct | 16.529 ms | 12.047 ms (nanoda) | ❌ 1.372× | 3.754 MiB | 2.766 MiB (nanoda) | ❌ 1.357× |
| perf/prop-struct-projections | 33.355 ms | 25.217 ms (nano-lean) | ❌ 1.323× | 6.254 MiB | 4.867 MiB (nanoda) | ❌ 1.285× |
| perf/refute-cheap-first | 25.845 ms | 11.389 ms (nanoda) | ❌ 2.269× | 4.004 MiB | 2.918 MiB (nanoda) | ❌ 1.372× |
| perf/refute-cheap-last | 28.465 ms | 14.380 ms (nano-lean) | ❌ 1.979× | 3.879 MiB | 3.297 MiB (nanoda) | ❌ 1.177× |
| perf/repeated-subproblem | 19.187 ms | 10.022 ms (nanoda) | ❌ 1.915× | 3.629 MiB | 2.766 MiB (nanoda) | ❌ 1.312× |
| perf/shared-subterm | 40.132 ms | 18.706 ms (nano-lean) | ❌ 2.145× | 6.879 MiB | 5.742 MiB (nanoda) | ❌ 1.198× |
| perf/shift-cascade | 31.896 ms | 15.334 ms (nanoda) | ❌ 2.080× | 5.129 MiB | 4.016 MiB (nanoda) | ❌ 1.277× |
| perf/short-circuit-and-bad | 779.590 ms | 1497.793 ms (nano-lean) | ✅ 0.520× | 112.395 MiB | 239.199 MiB (slean) | ✅ 0.470× |
| perf/short-circuit-and | 78.763 ms | 53.977 ms (nano-lean) | ❌ 1.459× | 14.629 MiB | 20.832 MiB (gruszka) | ✅ 0.702× |
| perf/unfold-before-literal-bad | 33.932 ms | 1095.635 ms (lean4lean) | ✅ 0.031× | 8.129 MiB | 232.984 MiB (lean4lean) | ✅ 0.035× |
| perf/unfold-before-literal-fallback | 50.173 ms | 2858.307 ms (nano-lean) | ✅ 0.018× | 9.879 MiB | 1048.566 MiB (gruszka) | ✅ 0.009× |
| perf/unfold-before-literal | 21.760 ms | 35.443 ms (gruszka) | ✅ 0.614× | 3.754 MiB | 8.477 MiB (gruszka) | ✅ 0.443× |
| perf/unroll-versus-evaluate | 21.925 ms | 11.352 ms (nanoda) | ❌ 1.931× | 4.754 MiB | 3.117 MiB (nanoda) | ❌ 1.525× |

## tutorial

| 分野/name | AITP time | min time | AITP比 | AITP RSS | min RSS | AITP比 |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: |
| tutorial/001_basicDef | 17.664 ms | 11.667 ms (nanoda) | ❌ 1.514× | 2.754 MiB | 2.766 MiB (nanoda) | ✅ 0.996× |
| tutorial/002_badDef | 17.896 ms | 11.165 ms (nanoda) | ❌ 1.603× | 2.879 MiB | 2.887 MiB (nanoda) | ✅ 0.997× |
| tutorial/003_arrowType | 20.922 ms | 10.529 ms (nanoda) | ❌ 1.987× | 2.879 MiB | 2.766 MiB (nanoda) | ❌ 1.041× |
| tutorial/004_dependentType | 18.857 ms | 10.973 ms (nanoda) | ❌ 1.718× | 2.879 MiB | 2.867 MiB (nanoda) | ❌ 1.004× |
| tutorial/005_constType | 19.077 ms | 10.150 ms (nanoda) | ❌ 1.879× | 2.879 MiB | 2.641 MiB (nanoda) | ❌ 1.090× |
| tutorial/006_betaReduction | 18.326 ms | 10.802 ms (nanoda) | ❌ 1.696× | 3.254 MiB | 2.641 MiB (nanoda) | ❌ 1.232× |
| tutorial/007_betaReduction2 | 18.683 ms | 10.311 ms (nanoda) | ❌ 1.812× | 3.254 MiB | 2.652 MiB (nanoda) | ❌ 1.227× |
| tutorial/008_forallSortWhnf | 22.090 ms | 10.162 ms (nanoda) | ❌ 2.174× | 3.254 MiB | 2.801 MiB (nanoda) | ❌ 1.162× |
| tutorial/009_forallSortBad | 16.642 ms | 12.455 ms (nano-lean) | ❌ 1.336× | 3.379 MiB | 2.832 MiB (nanoda) | ❌ 1.193× |
| tutorial/010_nonTypeType | 22.301 ms | 11.349 ms (nanoda) | ❌ 1.965× | 3.254 MiB | 2.742 MiB (nanoda) | ❌ 1.187× |
| tutorial/011_nonTypeAxiom | 14.514 ms | 12.709 ms (nanoda) | ❌ 1.142× | 3.254 MiB | 2.832 MiB (nanoda) | ❌ 1.149× |
| tutorial/012_nonPropThm | 20.571 ms | 10.101 ms (nanoda) | ❌ 2.037× | 2.754 MiB | 2.766 MiB (nanoda) | ✅ 0.996× |
| tutorial/013_thmProof | 22.359 ms | 10.602 ms (nanoda) | ❌ 2.109× | 3.254 MiB | 2.801 MiB (nanoda) | ❌ 1.162× |
| tutorial/014_selfProof | 21.966 ms | 9.841 ms (nanoda) | ❌ 2.232× | 3.004 MiB | 2.891 MiB (nanoda) | ❌ 1.039× |
| tutorial/015_levelComp1 | 14.861 ms | 10.509 ms (nanoda) | ❌ 1.414× | 2.754 MiB | 2.766 MiB (nanoda) | ✅ 0.996× |
| tutorial/016_levelComp2 | 17.757 ms | 10.466 ms (nanoda) | ❌ 1.697× | 2.754 MiB | 2.762 MiB (nanoda) | ✅ 0.997× |
| tutorial/017_levelComp3 | 18.168 ms | 10.111 ms (nanoda) | ❌ 1.797× | 2.754 MiB | 2.742 MiB (nanoda) | ❌ 1.004× |
| tutorial/018_levelParams | 21.232 ms | 9.833 ms (nanoda) | ❌ 2.159× | 3.254 MiB | 2.758 MiB (nanoda) | ❌ 1.180× |
| tutorial/019_tut06_bad01 | 17.324 ms | 10.739 ms (nanoda) | ❌ 1.613× | 2.629 MiB | 2.895 MiB (nanoda) | ✅ 0.908× |
| tutorial/020_levelComp4 | 19.419 ms | 11.373 ms (nanoda) | ❌ 1.707× | 2.754 MiB | 2.641 MiB (nanoda) | ❌ 1.043× |
| tutorial/021_levelComp5 | 18.166 ms | 10.644 ms (nanoda) | ❌ 1.707× | 2.879 MiB | 2.641 MiB (nanoda) | ❌ 1.090× |
| tutorial/022_imax1 | 18.930 ms | 11.355 ms (nanoda) | ❌ 1.667× | 2.879 MiB | 2.738 MiB (nanoda) | ❌ 1.051× |
| tutorial/023_imax2 | 19.454 ms | 10.490 ms (nanoda) | ❌ 1.855× | 3.004 MiB | 2.789 MiB (nanoda) | ❌ 1.077× |
| tutorial/024_levelMaxComm | 21.764 ms | 10.283 ms (nanoda) | ❌ 2.116× | 3.004 MiB | 2.633 MiB (nanoda) | ❌ 1.141× |
| tutorial/025_levelMaxAssoc | 19.510 ms | 11.583 ms (nanoda) | ❌ 1.684× | 3.004 MiB | 2.797 MiB (nanoda) | ❌ 1.074× |
| tutorial/026_levelMaxIdem | 17.466 ms | 10.687 ms (nanoda) | ❌ 1.634× | 2.879 MiB | 2.867 MiB (nanoda) | ❌ 1.004× |
| tutorial/027_levelMaxAbsorb | 14.590 ms | 10.204 ms (nanoda) | ❌ 1.430× | 3.004 MiB | 2.801 MiB (nanoda) | ❌ 1.073× |
| tutorial/028_inferVar | 24.187 ms | 11.871 ms (nanoda) | ❌ 2.037× | 2.879 MiB | 2.641 MiB (nanoda) | ❌ 1.090× |
| tutorial/029_defEqLambda | 18.404 ms | 11.253 ms (nanoda) | ❌ 1.635× | 3.129 MiB | 2.805 MiB (nanoda) | ❌ 1.116× |
| tutorial/030_peano1 | 16.852 ms | 9.673 ms (nanoda) | ❌ 1.742× | 3.379 MiB | 2.730 MiB (nanoda) | ❌ 1.237× |
| tutorial/031_peano2 | 17.596 ms | 10.370 ms (nanoda) | ❌ 1.697× | 3.504 MiB | 2.789 MiB (nanoda) | ❌ 1.256× |
| tutorial/032_peano3 | 23.685 ms | 10.678 ms (nanoda) | ❌ 2.218× | 3.504 MiB | 2.742 MiB (nanoda) | ❌ 1.278× |
| tutorial/033_letType | 16.484 ms | 10.194 ms (nanoda) | ❌ 1.617× | 2.879 MiB | 2.758 MiB (nanoda) | ❌ 1.044× |
| tutorial/034_letTypeDep | 17.298 ms | 11.313 ms (nanoda) | ❌ 1.529× | 3.129 MiB | 2.789 MiB (nanoda) | ❌ 1.122× |
| tutorial/035_letRed | 17.106 ms | 9.703 ms (nanoda) | ❌ 1.763× | 3.004 MiB | 2.641 MiB (nanoda) | ❌ 1.138× |
| tutorial/036_empty | 20.543 ms | 10.972 ms (nanoda) | ❌ 1.872× | 3.254 MiB | 2.742 MiB (nanoda) | ❌ 1.187× |
| tutorial/037_boolType | 19.344 ms | 10.835 ms (nanoda) | ❌ 1.785× | 3.379 MiB | 2.867 MiB (nanoda) | ❌ 1.178× |
| tutorial/038_twoBool | 19.797 ms | 10.253 ms (nanoda) | ❌ 1.931× | 3.379 MiB | 2.758 MiB (nanoda) | ❌ 1.225× |
| tutorial/039_andType | 16.304 ms | 10.487 ms (nanoda) | ❌ 1.555× | 3.254 MiB | 2.742 MiB (nanoda) | ❌ 1.187× |
| tutorial/040_prodType | 19.354 ms | 10.837 ms (nanoda) | ❌ 1.786× | 3.504 MiB | 2.797 MiB (nanoda) | ❌ 1.253× |
| tutorial/041_pprodType | 22.751 ms | 10.913 ms (nanoda) | ❌ 2.085× | 3.504 MiB | 2.867 MiB (nanoda) | ❌ 1.222× |
| tutorial/042_pUnitType | 18.584 ms | 10.621 ms (nanoda) | ❌ 1.750× | 3.379 MiB | 2.824 MiB (nanoda) | ❌ 1.196× |
| tutorial/043_eqType | 19.735 ms | 11.212 ms (nanoda) | ❌ 1.760× | 3.254 MiB | 2.641 MiB (nanoda) | ❌ 1.232× |
| tutorial/044_natDef | 32.457 ms | 10.719 ms (nanoda) | ❌ 3.028× | 3.379 MiB | 2.797 MiB (nanoda) | ❌ 1.208× |
| tutorial/045_rbTreeDef | 27.756 ms | 12.026 ms (nano-lean) | ❌ 2.308× | 3.504 MiB | 2.641 MiB (nanoda) | ❌ 1.327× |
| tutorial/046_inductBadNonSort | 24.628 ms | 10.906 ms (nanoda) | ❌ 2.258× | 3.004 MiB | 2.895 MiB (nanoda) | ❌ 1.038× |
| tutorial/047_inductBadNonSort2 | 22.684 ms | 9.635 ms (nanoda) | ❌ 2.354× | 2.754 MiB | 2.895 MiB (nanoda) | ✅ 0.951× |
| tutorial/048_inductLevelParam | 20.694 ms | 10.146 ms (nanoda) | ❌ 2.040× | 2.504 MiB | 2.957 MiB (nanoda) | ✅ 0.847× |
| tutorial/049_inductTooFewParams | 15.343 ms | 10.298 ms (nanoda) | ❌ 1.490× | 2.504 MiB | 2.895 MiB (nanoda) | ✅ 0.865× |
| tutorial/050_inductWrongCtorParams | 60.065 ms | 10.606 ms (con-ron) | ❌ 5.663× | 2.754 MiB | 2.852 MiB (nanoda) | ✅ 0.966× |
| tutorial/051_inductWrongCtorResParams | 21.843 ms | 11.371 ms (con-ron) | ❌ 1.921× | 2.504 MiB | 2.816 MiB (nanoda) | ✅ 0.889× |
| tutorial/052_inductWrongCtorResLevel | 16.959 ms | 9.851 ms (nanoda) | ❌ 1.722× | 2.629 MiB | 2.832 MiB (nanoda) | ✅ 0.928× |
| tutorial/053_inductInIndex | 19.872 ms | 10.827 ms (nanoda) | ❌ 1.835× | 2.754 MiB | 2.816 MiB (nanoda) | ✅ 0.978× |
| tutorial/054_indNeg | 21.630 ms | 10.127 ms (con-ron) | ❌ 2.136× | 2.504 MiB | 2.957 MiB (nanoda) | ✅ 0.847× |
| tutorial/055_reduceCtorParam.mk | 18.801 ms | 10.079 ms (nanoda) | ❌ 1.865× | 3.504 MiB | 2.789 MiB (nanoda) | ❌ 1.256× |
| tutorial/056_reduceCtorType.mk | 18.694 ms | 10.437 ms (nanoda) | ❌ 1.791× | 3.004 MiB | 2.895 MiB (nanoda) | ❌ 1.038× |
| tutorial/057_indNegReducible | 97.883 ms | 10.311 ms (nanoda) | ❌ 9.493× | 3.129 MiB | 2.891 MiB (nanoda) | ❌ 1.082× |
| tutorial/058_predWithTypeField | 18.434 ms | 11.007 ms (nanoda) | ❌ 1.675× | 3.254 MiB | 2.789 MiB (nanoda) | ❌ 1.167× |
| tutorial/059_typeWithTypeField | 21.149 ms | 10.218 ms (nanoda) | ❌ 2.070× | 3.379 MiB | 2.742 MiB (nanoda) | ❌ 1.232× |
| tutorial/060_typeWithTypeFieldPoly | 24.117 ms | 10.409 ms (nanoda) | ❌ 2.317× | 3.254 MiB | 2.660 MiB (nanoda) | ❌ 1.223× |
| tutorial/061_typeWithTooHighTypeField.mk | 22.847 ms | 10.692 ms (con-ron) | ❌ 2.137× | 2.629 MiB | 2.883 MiB (nanoda) | ✅ 0.912× |
| tutorial/062_emptyRec | 44.145 ms | 10.581 ms (nanoda) | ❌ 4.172× | 3.379 MiB | 2.699 MiB (nanoda) | ❌ 1.252× |
| tutorial/063_boolRec | 21.114 ms | 10.587 ms (nanoda) | ❌ 1.994× | 3.504 MiB | 2.641 MiB (nanoda) | ❌ 1.327× |
| tutorial/064_twoBoolRec | 21.072 ms | 10.386 ms (nanoda) | ❌ 2.029× | 3.379 MiB | 2.641 MiB (nanoda) | ❌ 1.280× |
| tutorial/065_andRec | 20.449 ms | 11.002 ms (nanoda) | ❌ 1.859× | 3.379 MiB | 2.660 MiB (nanoda) | ❌ 1.270× |
| tutorial/066_prodRec | 23.638 ms | 12.030 ms (nano-lean) | ❌ 1.965× | 3.504 MiB | 2.742 MiB (nanoda) | ❌ 1.278× |
| tutorial/067_pprodRec | 23.557 ms | 11.541 ms (nanoda) | ❌ 2.041× | 3.629 MiB | 2.789 MiB (nanoda) | ❌ 1.301× |
| tutorial/068_punitRec | 19.872 ms | 10.035 ms (nanoda) | ❌ 1.980× | 3.504 MiB | 2.641 MiB (nanoda) | ❌ 1.327× |
| tutorial/069_eqRec | 21.056 ms | 10.301 ms (nanoda) | ❌ 2.044× | 3.254 MiB | 2.742 MiB (nanoda) | ❌ 1.187× |
| tutorial/070_nRec | 22.706 ms | 10.154 ms (nanoda) | ❌ 2.236× | 3.379 MiB | 2.742 MiB (nanoda) | ❌ 1.232× |
| tutorial/071_rbTreeRef | 17.845 ms | 9.657 ms (nanoda) | ❌ 1.848× | 3.629 MiB | 2.641 MiB (nanoda) | ❌ 1.374× |
| tutorial/072_boolPropRec | 18.468 ms | 10.335 ms (nanoda) | ❌ 1.787× | 3.379 MiB | 2.742 MiB (nanoda) | ❌ 1.232× |
| tutorial/073_BogusRecursor | 19.641 ms | 10.662 ms (nano-lean) | ❌ 1.842× | 3.254 MiB | 2.883 MiB (nanoda) | ❌ 1.129× |
| tutorial/074_existsRec | 20.048 ms | 11.550 ms (nanoda) | ❌ 1.736× | 3.379 MiB | 2.793 MiB (nanoda) | ❌ 1.210× |
| tutorial/075_typeSingletonRecReduction | 20.578 ms | 10.517 ms (nanoda) | ❌ 1.957× | 3.629 MiB | 2.867 MiB (nanoda) | ❌ 1.266× |
| tutorial/076_sortElimPropRec | 21.101 ms | 10.860 ms (nanoda) | ❌ 1.943× | 3.379 MiB | 2.730 MiB (nanoda) | ❌ 1.237× |
| tutorial/077_sortElimProp2Rec | 20.638 ms | 10.952 ms (nanoda) | ❌ 1.884× | 3.629 MiB | 2.742 MiB (nanoda) | ❌ 1.323× |
| tutorial/078_boolRecEqns | 16.681 ms | 10.977 ms (nanoda) | ❌ 1.520× | 3.629 MiB | 2.762 MiB (nanoda) | ❌ 1.314× |
| tutorial/079_prodRecEqns | 25.850 ms | 10.847 ms (nanoda) | ❌ 2.383× | 3.629 MiB | 2.652 MiB (nanoda) | ❌ 1.368× |
| tutorial/080_nRecReduction | 20.381 ms | 13.004 ms (nano-lean) | ❌ 1.567× | 3.629 MiB | 2.730 MiB (nanoda) | ❌ 1.329× |
| tutorial/081_listRecReduction | 21.753 ms | 11.894 ms (nanoda) | ❌ 1.829× | 3.629 MiB | 2.922 MiB (nanoda) | ❌ 1.242× |
| tutorial/082_RBTree.id_spec | 18.071 ms | 11.483 ms (nanoda) | ❌ 1.574× | 3.754 MiB | 3.039 MiB (nanoda) | ❌ 1.235× |
| tutorial/083_And.right | 19.772 ms | 12.405 ms (nanoda) | ❌ 1.594× | 3.379 MiB | 2.758 MiB (nanoda) | ❌ 1.225× |
| tutorial/084_Prod.snd | 16.994 ms | 11.657 ms (nanoda) | ❌ 1.458× | 3.379 MiB | 2.660 MiB (nanoda) | ❌ 1.270× |
| tutorial/085_PProd.snd | 22.964 ms | 12.034 ms (nanoda) | ❌ 1.908× | 3.379 MiB | 2.742 MiB (nanoda) | ❌ 1.232× |
| tutorial/086_PSigma.snd | 18.055 ms | 10.893 ms (nanoda) | ❌ 1.658× | 3.504 MiB | 2.766 MiB (nanoda) | ❌ 1.267× |
| tutorial/087_projOutOfRange | 23.413 ms | 10.050 ms (nanoda) | ❌ 2.330× | 3.254 MiB | 2.812 MiB (nanoda) | ❌ 1.157× |
| tutorial/088_projNotStruct | 15.203 ms | 11.139 ms (nanoda) | ❌ 1.365× | 3.379 MiB | 2.742 MiB (nanoda) | ❌ 1.232× |
| tutorial/089_projProp1 | 20.651 ms | 11.241 ms (nanoda) | ❌ 1.837× | 3.379 MiB | 2.742 MiB (nanoda) | ❌ 1.232× |
| tutorial/090_projProp2 | 21.064 ms | 10.617 ms (nanoda) | ❌ 1.984× | 3.379 MiB | 2.812 MiB (nanoda) | ❌ 1.201× |
| tutorial/091_projProp3 | 16.124 ms | 11.041 ms (nanoda) | ❌ 1.460× | 3.379 MiB | 2.742 MiB (nanoda) | ❌ 1.232× |
| tutorial/092_projProp4 | 23.429 ms | 11.108 ms (nanoda) | ❌ 2.109× | 3.379 MiB | 2.793 MiB (nanoda) | ❌ 1.210× |
| tutorial/093_projProp5 | 19.075 ms | 10.781 ms (nanoda) | ❌ 1.769× | 3.379 MiB | 2.891 MiB (nanoda) | ❌ 1.169× |
| tutorial/094_projProp6 | 24.553 ms | 11.520 ms (nano-lean) | ❌ 2.131× | 3.379 MiB | 2.895 MiB (nanoda) | ❌ 1.167× |
| tutorial/095_projDataIndexRec | 20.271 ms | 10.585 ms (nanoda) | ❌ 1.915× | 3.504 MiB | 2.758 MiB (nanoda) | ❌ 1.271× |
| tutorial/096_projIndexData | 21.639 ms | 11.453 ms (nanoda) | ❌ 1.889× | 3.379 MiB | 2.914 MiB (nanoda) | ❌ 1.160× |
| tutorial/097_projIndexData2 | 17.440 ms | 10.643 ms (nanoda) | ❌ 1.639× | 3.379 MiB | 3.008 MiB (nanoda) | ❌ 1.123× |
| tutorial/098_projRed | 18.392 ms | 11.518 ms (nano-lean) | ❌ 1.597× | 3.629 MiB | 2.652 MiB (nanoda) | ❌ 1.368× |
| tutorial/099_ruleK | 22.845 ms | 10.699 ms (nano-lean) | ❌ 2.135× | 3.629 MiB | 2.801 MiB (nanoda) | ❌ 1.296× |
| tutorial/100_ruleKbad | 18.319 ms | 11.111 ms (nanoda) | ❌ 1.649× | 3.629 MiB | 2.887 MiB (nanoda) | ❌ 1.257× |
| tutorial/101_ruleKAcc | 21.252 ms | 11.197 ms (nanoda) | ❌ 1.898× | 3.629 MiB | 2.895 MiB (nanoda) | ❌ 1.254× |
| tutorial/102_aNatLit | 15.992 ms | 10.950 ms (nanoda) | ❌ 1.460× | 3.379 MiB | 2.742 MiB (nanoda) | ❌ 1.232× |
| tutorial/103_natLitEq | 38.120 ms | 10.643 ms (nanoda) | ❌ 3.582× | 3.629 MiB | 2.867 MiB (nanoda) | ❌ 1.266× |
| tutorial/104_proofIrrelevance | 16.242 ms | 10.686 ms (nanoda) | ❌ 1.520× | 3.504 MiB | 2.789 MiB (nanoda) | ❌ 1.256× |
| tutorial/105_proofIrrelevanceBad | 21.550 ms | 10.799 ms (nanoda) | ❌ 1.995× | 3.504 MiB | 2.895 MiB (nanoda) | ❌ 1.211× |
| tutorial/106_proofIrrelevanceWhnf | 20.419 ms | 10.565 ms (nano-lean) | ❌ 1.933× | 3.504 MiB | 2.758 MiB (nanoda) | ❌ 1.271× |
| tutorial/107_proofIrrelevanceUnderBinder | 22.730 ms | 11.160 ms (nanoda) | ❌ 2.037× | 3.379 MiB | 2.762 MiB (nanoda) | ❌ 1.223× |
| tutorial/108_unitEta1 | 20.612 ms | 11.095 ms (nanoda) | ❌ 1.858× | 3.629 MiB | 2.742 MiB (nanoda) | ❌ 1.323× |
| tutorial/109_unitEta2 | 17.514 ms | 11.332 ms (nanoda) | ❌ 1.545× | 3.629 MiB | 2.758 MiB (nanoda) | ❌ 1.316× |
| tutorial/110_unitEta3 | 22.010 ms | 10.719 ms (nanoda) | ❌ 2.053× | 3.629 MiB | 2.742 MiB (nanoda) | ❌ 1.323× |
| tutorial/111_indexedUnitEta | 18.631 ms | 10.891 ms (nanoda) | ❌ 1.711× | 3.629 MiB | 2.742 MiB (nanoda) | ❌ 1.323× |
| tutorial/112_structEta | 21.632 ms | 11.104 ms (nanoda) | ❌ 1.948× | 3.504 MiB | 2.766 MiB (nanoda) | ❌ 1.267× |
| tutorial/113_indexedStructEta | 17.178 ms | 12.478 ms (nanoda) | ❌ 1.377× | 3.629 MiB | 2.730 MiB (nanoda) | ❌ 1.329× |
| tutorial/114_funEta | 24.800 ms | 11.718 ms (nano-lean) | ❌ 2.116× | 3.504 MiB | 2.789 MiB (nanoda) | ❌ 1.256× |
| tutorial/115_funEtaDep | 17.951 ms | 12.290 ms (nanoda) | ❌ 1.461× | 3.504 MiB | 2.641 MiB (nanoda) | ❌ 1.327× |
| tutorial/116_funEtaBad | 20.275 ms | 11.310 ms (nanoda) | ❌ 1.793× | 3.504 MiB | 2.895 MiB (nanoda) | ❌ 1.211× |
| tutorial/117_reflOccLeft | 22.219 ms | 9.970 ms (nanoda) | ❌ 2.229× | 3.379 MiB | 2.941 MiB (nanoda) | ❌ 1.149× |
| tutorial/118_reflOccInIndex | 18.341 ms | 11.268 ms (nanoda) | ❌ 1.628× | 3.379 MiB | 2.957 MiB (nanoda) | ❌ 1.143× |
| tutorial/119_reduceCtorParamRefl.mk | 20.420 ms | 10.945 ms (nanoda) | ❌ 1.866× | 3.504 MiB | 2.734 MiB (nanoda) | ❌ 1.281× |
| tutorial/120_reduceCtorParamRefl2.mk | 15.426 ms | 9.912 ms (nanoda) | ❌ 1.556× | 3.504 MiB | 2.789 MiB (nanoda) | ❌ 1.256× |
| tutorial/121_rTreeRec | 24.723 ms | 10.456 ms (nanoda) | ❌ 2.364× | 3.629 MiB | 2.770 MiB (nanoda) | ❌ 1.310× |
| tutorial/122_rtreeRecReduction | 15.208 ms | 11.978 ms (nanoda) | ❌ 1.270× | 3.629 MiB | 2.742 MiB (nanoda) | ❌ 1.323× |
| tutorial/123_accRecType | 19.772 ms | 10.989 ms (nanoda) | ❌ 1.799× | 3.504 MiB | 2.742 MiB (nanoda) | ❌ 1.278× |
| tutorial/124_accRecReduction | 19.999 ms | 10.994 ms (nanoda) | ❌ 1.819× | 3.629 MiB | 2.766 MiB (nanoda) | ❌ 1.312× |
| tutorial/125_accRecNoEta | 18.618 ms | 11.351 ms (nanoda) | ❌ 1.640× | 3.629 MiB | 2.891 MiB (nanoda) | ❌ 1.255× |
| tutorial/126_quotMkType | 17.233 ms | 11.079 ms (nanoda) | ❌ 1.555× | 3.379 MiB | 2.801 MiB (nanoda) | ❌ 1.206× |
| tutorial/127_quotIndType | 16.267 ms | 10.379 ms (nanoda) | ❌ 1.567× | 3.379 MiB | 2.789 MiB (nanoda) | ❌ 1.211× |
| tutorial/128_quotLiftType | 21.494 ms | 10.559 ms (nanoda) | ❌ 2.036× | 3.379 MiB | 2.766 MiB (nanoda) | ❌ 1.222× |
| tutorial/129_quotSoundType | 16.902 ms | 10.234 ms (nanoda) | ❌ 1.652× | 3.379 MiB | 2.742 MiB (nanoda) | ❌ 1.232× |
| tutorial/130_quotLiftReduction | 19.022 ms | 10.541 ms (nanoda) | ❌ 1.805× | 3.504 MiB | 2.730 MiB (nanoda) | ❌ 1.283× |
| tutorial/131_quotIndReduction | 20.058 ms | 10.863 ms (nanoda) | ❌ 1.846× | 3.504 MiB | 2.742 MiB (nanoda) | ❌ 1.278× |
| tutorial/132_dup_defs | 20.140 ms | 9.199 ms (nanoda) | ❌ 2.189× | 2.879 MiB | 2.660 MiB (nanoda) | ❌ 1.082× |
| tutorial/133_dup_ind_def | 19.962 ms | 9.931 ms (nanoda) | ❌ 2.010× | 2.879 MiB | 2.664 MiB (nanoda) | ❌ 1.081× |
| tutorial/134_dup_ctor_def | 16.957 ms | 10.277 ms (nanoda) | ❌ 1.650× | 2.879 MiB | 2.758 MiB (nanoda) | ❌ 1.044× |
| tutorial/135_dup_rec_def | 15.572 ms | 9.983 ms (nanoda) | ❌ 1.560× | 3.129 MiB | 2.766 MiB (nanoda) | ❌ 1.131× |
| tutorial/136_misnamed_rec_user | 12.931 ms | 10.923 ms (nanoda) | ❌ 1.184× | 2.504 MiB | 2.793 MiB (nanoda) | ✅ 0.897× |
| tutorial/137_dup_rec_def2 | 12.588 ms | 10.280 ms (nanoda) | ❌ 1.225× | 2.879 MiB | 2.883 MiB (nanoda) | ✅ 0.999× |
| tutorial/138_dup_ctor_rec | 13.770 ms | 10.401 ms (nano-lean) | ❌ 1.324× | 3.004 MiB | 2.555 MiB (nanoda) | ❌ 1.176× |
| tutorial/139_DupConCon | 15.381 ms | 8.464 ms (nanoda) | ❌ 1.817× | 2.504 MiB | 2.617 MiB (nanoda) | ✅ 0.957× |
| tutorial/140_falseFromUnsafe | 14.050 ms | 13.605 ms (nano-lean) | ❌ 1.033× | 3.254 MiB | 4.117 MiB (nano-lean) | ✅ 0.790× |
| tutorial/141_falseFromPartial | 15.199 ms | 10.940 ms (nano-lean) | ❌ 1.389× | 3.254 MiB | 4.039 MiB (nano-lean) | ✅ 0.806× |
