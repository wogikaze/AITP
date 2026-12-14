# Arena の時間と最大 RSS

[2026-12-14 の同一機での計測](2026-12-14-arena-latest-comparison.md)を使用。AITP比は **AITP ÷ 他チェッカーの最小値**。✅ は AITP の方が小さく、❌ は大きい。＝ は同値。判定には丸め前の値を使う。

各行の全ケースに正解した外部チェッカーから、時間と RSS の最小値を別々に選んだ。AITP の4スレッド版は比較対象外。分野別の時間は経過時間の合計、RSS はピークの最大値。各ケースの計測は1回。

[生データ](raw/arena-local-latest.json)から `python3 scripts/arena-table.py > profiling/arena-table.md` で再生成できる。

## 集計と大規模ケース

| 分野/name | AITP time | min time | AITP比 | AITP RSS | min RSS | AITP比 |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: |
| 全体（242件） | 23.687 s | 43.310 s (gruszka) | ✅ 0.547× | 635.012 MiB | 1048.566 MiB (gruszka) | ✅ 0.606× |
| 小規模（237件） | 7.970 s | 30.640 s (gruszka) | ✅ 0.260× | 121.484 MiB | 1048.566 MiB (gruszka) | ✅ 0.116× |
| 大規模（5件） | 15.717 s | 12.670 s (gruszka) | ❌ 1.241× | 635.012 MiB | 668.969 MiB (gruszka) | ✅ 0.949× |
| bugs（41件） | 585.580 ms | 563.521 ms (nanoda) | ❌ 1.039× | 6.305 MiB | 4.289 MiB (nanoda) | ❌ 1.470× |
| corner-cases（1件） | 13.699 ms | 10.733 ms (nanoda) | ❌ 1.276× | 4.305 MiB | 2.871 MiB (nanoda) | ❌ 1.499× |
| other（10件） | 123.531 ms | 209.910 ms (slean) | ✅ 0.588× | 4.680 MiB | 6.457 MiB (gruszka) | ✅ 0.725× |
| perf（44件） | 5.224 s | 24.533 s (gruszka) | ✅ 0.213× | 121.484 MiB | 1048.566 MiB (gruszka) | ✅ 0.116× |
| tutorial（141件） | 2.023 s | 1.782 s (nano-lean) | ❌ 1.135× | 4.680 MiB | 6.496 MiB (nano-lean) | ✅ 0.720× |
| cedar | 3.752 s | 5.830 s (gruszka) | ✅ 0.644× | 635.012 MiB | 450.152 MiB (gruszka) | ❌ 1.411× |
| init-prelude | 60.734 ms | 37.647 ms (slean) | ❌ 1.613× | 12.043 MiB | 8.000 MiB (nanoda) | ❌ 1.505× |
| init | 2.353 s | 1.795 s (gruszka) | ❌ 1.311× | 216.895 MiB | 229.602 MiB (gruszka) | ✅ 0.945× |
| reachability | 4.620 s | 1.915 s (gruszka) | ❌ 2.413× | 394.094 MiB | 386.594 MiB (slean) | ❌ 1.019× |
| std | 4.931 s | 3.077 s (gruszka) | ❌ 1.602× | 351.441 MiB | 338.574 MiB (gruszka) | ❌ 1.038× |

## bugs

| 分野/name | AITP time | min time | AITP比 | AITP RSS | min RSS | AITP比 |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: |
| bugs/closure-level-subst | 13.930 ms | 13.846 ms (nano-lean) | ❌ 1.006× | 4.305 MiB | 2.895 MiB (nanoda) | ❌ 1.487× |
| bugs/const-level-arity | 12.668 ms | 10.253 ms (nanoda) | ❌ 1.236× | 4.117 MiB | 2.867 MiB (nanoda) | ❌ 1.436× |
| bugs/constlevels | 14.495 ms | 11.296 ms (nanoda) | ❌ 1.283× | 4.555 MiB | 2.793 MiB (nanoda) | ❌ 1.631× |
| bugs/ctor-num-fields | 14.221 ms | 11.251 ms (nanoda) | ❌ 1.264× | 4.430 MiB | 3.082 MiB (nanoda) | ❌ 1.437× |
| bugs/eta-ctor-alias | 16.305 ms | 10.740 ms (nanoda) | ❌ 1.518× | 4.555 MiB | 2.895 MiB (nanoda) | ❌ 1.574× |
| bugs/inductive-forged-all | 18.697 ms | 10.337 ms (nanoda) | ❌ 1.809× | 4.305 MiB | 2.535 MiB (nanoda) | ❌ 1.698× |
| bugs/inductive-split-all | 13.030 ms | 12.394 ms (nanoda) | ❌ 1.051× | 4.180 MiB | 2.551 MiB (nanoda) | ❌ 1.639× |
| bugs/k-rec-conv | 17.297 ms | 12.567 ms (nanoda) | ❌ 1.376× | 4.617 MiB | 2.793 MiB (nanoda) | ❌ 1.653× |
| bugs/large-elim-param | 13.414 ms | 12.488 ms (nanoda) | ❌ 1.074× | 4.305 MiB | 2.887 MiB (nanoda) | ❌ 1.491× |
| bugs/large-elim-prop-bool | 14.820 ms | 12.732 ms (nanoda) | ❌ 1.164× | 4.430 MiB | 2.977 MiB (nanoda) | ❌ 1.488× |
| bugs/level-imax-leq | 13.734 ms | 12.892 ms (nanoda) | ❌ 1.065× | 3.930 MiB | 2.895 MiB (nanoda) | ❌ 1.358× |
| bugs/level-imax-normalization | 12.916 ms | 12.594 ms (nanoda) | ❌ 1.026× | 4.555 MiB | 2.812 MiB (nanoda) | ❌ 1.619× |
| bugs/loose-bvar-value | 11.686 ms | 12.569 ms (nanoda) | ✅ 0.930× | 4.180 MiB | 2.820 MiB (nanoda) | ❌ 1.482× |
| bugs/nat-log2-not-native-bad | 13.086 ms | 12.436 ms (nanoda) | ❌ 1.052× | 4.680 MiB | 2.934 MiB (nanoda) | ❌ 1.595× |
| bugs/nat-log2-not-native | 12.624 ms | 12.276 ms (nanoda) | ❌ 1.028× | 4.461 MiB | 2.766 MiB (nanoda) | ❌ 1.613× |
| bugs/nat-rec-k-lie | 10.999 ms | 13.048 ms (nanoda) | ✅ 0.843× | 4.305 MiB | 2.742 MiB (nanoda) | ❌ 1.570× |
| bugs/nat-rec-rules | 12.231 ms | 11.987 ms (nanoda) | ❌ 1.020× | 4.180 MiB | 2.895 MiB (nanoda) | ❌ 1.444× |
| bugs/nat-shift-huge | 16.998 ms | 18.735 ms (nanoda) | ✅ 0.907× | 4.930 MiB | 3.492 MiB (nanoda) | ❌ 1.412× |
| bugs/nested-name-capture | 13.565 ms | 16.162 ms (nanoda) | ✅ 0.839× | 4.680 MiB | 2.910 MiB (nanoda) | ❌ 1.608× |
| bugs/nested-rec-hijack | 12.524 ms | 11.903 ms (nanoda) | ❌ 1.052× | 4.430 MiB | 2.742 MiB (nanoda) | ❌ 1.615× |
| bugs/nested-rec-rule-nfields | 11.447 ms | 15.979 ms (nano-lean) | ✅ 0.716× | 4.555 MiB | 3.039 MiB (nanoda) | ❌ 1.499× |
| bugs/nested-unused-param | 13.430 ms | 14.110 ms (nanoda) | ✅ 0.952× | 4.680 MiB | 3.078 MiB (nanoda) | ❌ 1.520× |
| bugs/open-term-cache-context | 11.254 ms | 11.569 ms (nanoda) | ✅ 0.973× | 4.305 MiB | 2.809 MiB (nanoda) | ❌ 1.533× |
| bugs/orphan-rec | 11.955 ms | 11.153 ms (nanoda) | ❌ 1.072× | 3.930 MiB | 2.551 MiB (nanoda) | ❌ 1.541× |
| bugs/pi-closure-context | 10.202 ms | 12.610 ms (nanoda) | ✅ 0.809× | 4.305 MiB | 2.734 MiB (nanoda) | ❌ 1.574× |
| bugs/proj-non-structure | 12.412 ms | 11.423 ms (nanoda) | ❌ 1.087× | 4.305 MiB | 2.793 MiB (nanoda) | ❌ 1.541× |
| bugs/proj-of-imax-prop | 12.943 ms | 11.631 ms (nanoda) | ❌ 1.113× | 4.555 MiB | 2.883 MiB (nanoda) | ❌ 1.580× |
| bugs/proj-of-param-prop | 11.538 ms | 12.580 ms (nanoda) | ✅ 0.917× | 4.504 MiB | 2.797 MiB (nanoda) | ❌ 1.610× |
| bugs/proj-of-stuck-prop | 18.126 ms | 18.467 ms (nano-lean) | ✅ 0.982× | 5.008 MiB | 3.520 MiB (nanoda) | ❌ 1.423× |
| bugs/proj-of-subst-prop | 17.145 ms | 17.717 ms (nanoda) | ✅ 0.968× | 4.930 MiB | 3.766 MiB (nanoda) | ❌ 1.309× |
| bugs/quot-bad-type | 13.466 ms | 12.217 ms (nanoda) | ❌ 1.102× | 4.367 MiB | 2.891 MiB (nanoda) | ❌ 1.511× |
| bugs/rec-k-lie | 13.804 ms | 11.953 ms (nanoda) | ❌ 1.155× | 4.180 MiB | 2.887 MiB (nanoda) | ❌ 1.448× |
| bugs/rec-missing-ih | 18.831 ms | 15.401 ms (nano-lean) | ❌ 1.223× | 4.805 MiB | 3.645 MiB (nanoda) | ❌ 1.318× |
| bugs/rec-of-subst-prop | 16.539 ms | 15.685 ms (nano-lean) | ❌ 1.054× | 4.941 MiB | 3.645 MiB (nanoda) | ❌ 1.356× |
| bugs/rec-rule-proof-irrel-nested | 11.969 ms | 13.111 ms (nanoda) | ✅ 0.913× | 4.430 MiB | 2.926 MiB (nanoda) | ❌ 1.514× |
| bugs/rec-rule-proof-irrel | 12.201 ms | 12.456 ms (nano-lean) | ✅ 0.980× | 4.430 MiB | 3.016 MiB (nanoda) | ❌ 1.469× |
| bugs/rec-rule-wrong-arg | 11.292 ms | 12.459 ms (nanoda) | ✅ 0.906× | 4.430 MiB | 2.984 MiB (nanoda) | ❌ 1.484× |
| bugs/rec-type-proof-irrel | 11.315 ms | 13.700 ms (nanoda) | ✅ 0.826× | 4.680 MiB | 2.855 MiB (nanoda) | ❌ 1.639× |
| bugs/str-lit-utf8-bad | 32.574 ms | 19.207 ms (nano-lean) | ❌ 1.696× | 6.305 MiB | 4.289 MiB (nanoda) | ❌ 1.470× |
| bugs/str-lit-utf8 | 20.766 ms | 17.278 ms (nano-lean) | ❌ 1.202× | 5.180 MiB | 4.141 MiB (nanoda) | ❌ 1.251× |
| bugs/unit-rec-rule | 13.130 ms | 11.450 ms (nanoda) | ❌ 1.147× | 4.180 MiB | 2.941 MiB (nanoda) | ❌ 1.421× |

## corner-cases

| 分野/name | AITP time | min time | AITP比 | AITP RSS | min RSS | AITP比 |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: |
| corner-cases/proof-param-ok | 13.699 ms | 10.733 ms (nanoda) | ❌ 1.276× | 4.305 MiB | 2.871 MiB (nanoda) | ❌ 1.499× |

## other

| 分野/name | AITP time | min time | AITP比 | AITP RSS | min RSS | AITP比 |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: |
| other/extra-rec | 11.660 ms | 9.802 ms (nanoda) | ❌ 1.190× | 3.930 MiB | 3.016 MiB (nanoda) | ❌ 1.303× |
| other/inductive-undeclared-universe | 11.866 ms | 9.864 ms (nanoda) | ❌ 1.203× | 4.055 MiB | 2.812 MiB (nanoda) | ❌ 1.442× |
| other/level-index-out-of-order | 10.413 ms | 17.347 ms (nano-lean) | ✅ 0.600× | 4.180 MiB | 4.418 MiB (nano-lean) | ✅ 0.946× |
| other/nat-lit-add-bad | 12.361 ms | 11.485 ms (nanoda) | ❌ 1.076× | 4.680 MiB | 2.793 MiB (nanoda) | ❌ 1.676× |
| other/nat-lit-add | 13.196 ms | 11.524 ms (nanoda) | ❌ 1.145× | 4.430 MiB | 2.852 MiB (nanoda) | ❌ 1.553× |
| other/nat-lit-ble | 11.237 ms | 11.672 ms (nanoda) | ✅ 0.963× | 4.555 MiB | 2.887 MiB (nanoda) | ❌ 1.578× |
| other/nat-lit-sub | 11.918 ms | 10.337 ms (nanoda) | ❌ 1.153× | 4.555 MiB | 2.766 MiB (nanoda) | ❌ 1.647× |
| other/orphan-ctor | 12.361 ms | 9.428 ms (nanoda) | ❌ 1.311× | 3.930 MiB | 2.609 MiB (nanoda) | ❌ 1.506× |
| other/proj-of-prop | 17.107 ms | 10.851 ms (nanoda) | ❌ 1.576× | 4.555 MiB | 2.793 MiB (nanoda) | ❌ 1.631× |
| other/sparse-name-index | 11.411 ms | 13.216 ms (nano-lean) | ✅ 0.863× | 3.930 MiB | 4.449 MiB (nano-lean) | ✅ 0.883× |

## perf

| 分野/name | AITP time | min time | AITP比 | AITP RSS | min RSS | AITP比 |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: |
| perf/app-lam | 54.862 ms | 33.419 ms (nano-lean) | ❌ 1.642× | 20.391 MiB | 16.031 MiB (gruszka) | ❌ 1.272× |
| perf/args-before-unfold | 15.043 ms | 13.553 ms (nanoda) | ❌ 1.110× | 5.480 MiB | 3.480 MiB (nanoda) | ❌ 1.575× |
| perf/beta-ladder | 39.776 ms | 29.137 ms (nano-lean) | ❌ 1.365× | 10.430 MiB | 11.133 MiB (gruszka) | ✅ 0.937× |
| perf/church-numerals | 39.567 ms | 25.734 ms (slean) | ❌ 1.538× | 16.875 MiB | 9.633 MiB (nano-lean) | ❌ 1.752× |
| perf/discarded-argument-match | 13.171 ms | 14.961 ms (nano-lean) | ✅ 0.880× | 4.680 MiB | 4.188 MiB (nanoda) | ❌ 1.118× |
| perf/discarded-argument | 14.053 ms | 16.608 ms (nanoda) | ✅ 0.846× | 4.691 MiB | 3.117 MiB (nanoda) | ❌ 1.505× |
| perf/folded-constant-first | 17.343 ms | 17.099 ms (nanoda) | ❌ 1.014× | 5.805 MiB | 4.016 MiB (nanoda) | ❌ 1.446× |
| perf/folded-constant-last | 15.595 ms | 15.795 ms (nanoda) | ✅ 0.987× | 5.805 MiB | 4.016 MiB (nanoda) | ❌ 1.446× |
| perf/fueled-chain | 35.434 ms | 29.814 ms (slean) | ❌ 1.189× | 7.805 MiB | 6.148 MiB (nanoda) | ❌ 1.269× |
| perf/gf3-matrix-product | 429.714 ms | 1130.012 ms (gruszka) | ✅ 0.380× | 20.324 MiB | 181.727 MiB (gruszka) | ✅ 0.112× |
| perf/grind-field-kernel-cancel | 435.835 ms | 727.915 ms (nano-lean) | ✅ 0.599× | 30.723 MiB | 169.203 MiB (slean) | ✅ 0.182× |
| perf/grind-ring-5 | 474.423 ms | 324.450 ms (gruszka) | ❌ 1.462× | 121.484 MiB | 88.004 MiB (slean) | ❌ 1.380× |
| perf/identical-nesting | 11.002 ms | 10.447 ms (nanoda) | ❌ 1.053× | 4.305 MiB | 2.750 MiB (nanoda) | ❌ 1.565× |
| perf/irrelevance-before-evaluation | 11.213 ms | 10.205 ms (nanoda) | ❌ 1.099× | 4.680 MiB | 2.789 MiB (nanoda) | ❌ 1.678× |
| perf/irrelevance-refutes | 11.956 ms | 14.542 ms (nanoda) | ✅ 0.822× | 4.430 MiB | 2.801 MiB (nanoda) | ❌ 1.582× |
| perf/ite-taken-branch-bad | 1.276 s | 0.494 s (gruszka) | ❌ 2.585× | 116.852 MiB | 96.855 MiB (lean4lean) | ❌ 1.206× |
| perf/ite-taken-branch | 73.426 ms | 56.540 ms (slean) | ❌ 1.299× | 15.844 MiB | 19.496 MiB (gruszka) | ✅ 0.813× |
| perf/let-fold | 19.041 ms | 18.860 ms (nano-lean) | ❌ 1.010× | 4.898 MiB | 7.742 MiB (gruszka) | ✅ 0.633× |
| perf/let-ladder | 35.953 ms | 26.454 ms (nano-lean) | ❌ 1.359× | 10.117 MiB | 10.422 MiB (gruszka) | ✅ 0.971× |
| perf/loop-unfolded-once-bad | 430.552 ms | 56.351 ms (gruszka) | ❌ 7.641× | 36.703 MiB | 13.348 MiB (nanoda) | ❌ 2.750× |
| perf/loop-unfolded-once | 137.230 ms | 54.505 ms (slean) | ❌ 2.518× | 20.242 MiB | 11.504 MiB (nanoda) | ❌ 1.760× |
| perf/magma-list-deep-n21 | 34.016 ms | 97.028 ms (slean) | ✅ 0.351× | 8.520 MiB | 30.785 MiB (gruszka) | ✅ 0.277× |
| perf/magma-list-deep-n36 | 121.168 ms | 769.573 ms (gruszka) | ✅ 0.157× | 10.953 MiB | 142.848 MiB (slean) | ✅ 0.077× |
| perf/magma-list-pair-n21 | 98.394 ms | 5715.626 ms (gruszka) | ✅ 0.017× | 12.609 MiB | 622.840 MiB (slean) | ✅ 0.020× |
| perf/magma-list-pair-n7 | 37.290 ms | 361.288 ms (slean) | ✅ 0.103× | 6.887 MiB | 62.328 MiB (slean) | ✅ 0.110× |
| perf/proj-app-lazy-delta | 15.675 ms | 15.078 ms (nano-lean) | ❌ 1.040× | 4.930 MiB | 6.496 MiB (gruszka) | ✅ 0.759× |
| perf/proj-applied-struct-arg-bad | 168.829 ms | 1267.980 ms (lean4lean) | ✅ 0.133× | 32.277 MiB | 234.031 MiB (lean4lean) | ✅ 0.138× |
| perf/proj-applied-struct-bad | 128.286 ms | 1167.469 ms (lean4lean) | ✅ 0.110× | 32.312 MiB | 234.414 MiB (lean4lean) | ✅ 0.138× |
| perf/proj-applied-struct | 15.810 ms | 19.021 ms (nano-lean) | ✅ 0.831× | 4.742 MiB | 6.613 MiB (gruszka) | ✅ 0.717× |
| perf/proj-cheap-struct | 16.834 ms | 15.548 ms (nanoda) | ❌ 1.083× | 4.555 MiB | 2.980 MiB (nanoda) | ❌ 1.528× |
| perf/proj-lazy-struct | 13.902 ms | 12.212 ms (nanoda) | ❌ 1.138× | 4.492 MiB | 2.891 MiB (nanoda) | ❌ 1.554× |
| perf/proj-stuck-struct | 12.197 ms | 12.047 ms (nanoda) | ❌ 1.012× | 4.555 MiB | 2.766 MiB (nanoda) | ❌ 1.647× |
| perf/prop-struct-projections | 21.244 ms | 25.217 ms (nano-lean) | ✅ 0.842× | 6.457 MiB | 4.867 MiB (nanoda) | ❌ 1.327× |
| perf/refute-cheap-first | 12.653 ms | 11.389 ms (nanoda) | ❌ 1.111× | 4.680 MiB | 2.918 MiB (nanoda) | ❌ 1.604× |
| perf/refute-cheap-last | 40.024 ms | 14.380 ms (nano-lean) | ❌ 2.783× | 5.055 MiB | 3.297 MiB (nanoda) | ❌ 1.533× |
| perf/repeated-subproblem | 13.125 ms | 10.022 ms (nanoda) | ❌ 1.310× | 4.367 MiB | 2.766 MiB (nanoda) | ❌ 1.579× |
| perf/shared-subterm | 25.520 ms | 18.706 ms (nano-lean) | ❌ 1.364× | 9.234 MiB | 5.742 MiB (nanoda) | ❌ 1.608× |
| perf/shift-cascade | 20.960 ms | 15.334 ms (nanoda) | ❌ 1.367× | 5.430 MiB | 4.016 MiB (nanoda) | ❌ 1.352× |
| perf/short-circuit-and-bad | 557.511 ms | 1497.793 ms (nano-lean) | ✅ 0.372× | 120.949 MiB | 239.199 MiB (slean) | ✅ 0.506× |
| perf/short-circuit-and | 86.731 ms | 53.977 ms (nano-lean) | ❌ 1.607× | 14.043 MiB | 20.832 MiB (gruszka) | ✅ 0.674× |
| perf/unfold-before-literal-bad | 18.245 ms | 1095.635 ms (lean4lean) | ✅ 0.017× | 7.430 MiB | 232.984 MiB (lean4lean) | ✅ 0.032× |
| perf/unfold-before-literal-fallback | 149.565 ms | 2858.307 ms (nano-lean) | ✅ 0.052× | 9.570 MiB | 1048.566 MiB (gruszka) | ✅ 0.009× |
| perf/unfold-before-literal | 13.129 ms | 35.443 ms (gruszka) | ✅ 0.370× | 4.555 MiB | 8.477 MiB (gruszka) | ✅ 0.537× |
| perf/unroll-versus-evaluate | 11.728 ms | 11.352 ms (nanoda) | ❌ 1.033× | 4.992 MiB | 3.117 MiB (nanoda) | ❌ 1.602× |

## tutorial

| 分野/name | AITP time | min time | AITP比 | AITP RSS | min RSS | AITP比 |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: |
| tutorial/001_basicDef | 16.730 ms | 11.667 ms (nanoda) | ❌ 1.434× | 4.180 MiB | 2.766 MiB (nanoda) | ❌ 1.511× |
| tutorial/002_badDef | 15.147 ms | 11.165 ms (nanoda) | ❌ 1.357× | 4.055 MiB | 2.887 MiB (nanoda) | ❌ 1.405× |
| tutorial/003_arrowType | 13.892 ms | 10.529 ms (nanoda) | ❌ 1.319× | 4.180 MiB | 2.766 MiB (nanoda) | ❌ 1.511× |
| tutorial/004_dependentType | 16.233 ms | 10.973 ms (nanoda) | ❌ 1.479× | 3.930 MiB | 2.867 MiB (nanoda) | ❌ 1.371× |
| tutorial/005_constType | 14.294 ms | 10.150 ms (nanoda) | ❌ 1.408× | 4.180 MiB | 2.641 MiB (nanoda) | ❌ 1.583× |
| tutorial/006_betaReduction | 16.015 ms | 10.802 ms (nanoda) | ❌ 1.482× | 4.242 MiB | 2.641 MiB (nanoda) | ❌ 1.607× |
| tutorial/007_betaReduction2 | 17.608 ms | 10.311 ms (nanoda) | ❌ 1.708× | 4.305 MiB | 2.652 MiB (nanoda) | ❌ 1.623× |
| tutorial/008_forallSortWhnf | 22.140 ms | 10.162 ms (nanoda) | ❌ 2.179× | 4.305 MiB | 2.801 MiB (nanoda) | ❌ 1.537× |
| tutorial/009_forallSortBad | 21.801 ms | 12.455 ms (nano-lean) | ❌ 1.750× | 4.242 MiB | 2.832 MiB (nanoda) | ❌ 1.498× |
| tutorial/010_nonTypeType | 13.381 ms | 11.349 ms (nanoda) | ❌ 1.179× | 4.180 MiB | 2.742 MiB (nanoda) | ❌ 1.524× |
| tutorial/011_nonTypeAxiom | 12.214 ms | 12.709 ms (nanoda) | ✅ 0.961× | 4.180 MiB | 2.832 MiB (nanoda) | ❌ 1.476× |
| tutorial/012_nonPropThm | 11.793 ms | 10.101 ms (nanoda) | ❌ 1.167× | 4.055 MiB | 2.766 MiB (nanoda) | ❌ 1.466× |
| tutorial/013_thmProof | 12.089 ms | 10.602 ms (nanoda) | ❌ 1.140× | 4.055 MiB | 2.801 MiB (nanoda) | ❌ 1.448× |
| tutorial/014_selfProof | 13.102 ms | 9.841 ms (nanoda) | ❌ 1.331× | 4.180 MiB | 2.891 MiB (nanoda) | ❌ 1.446× |
| tutorial/015_levelComp1 | 11.439 ms | 10.509 ms (nanoda) | ❌ 1.089× | 3.992 MiB | 2.766 MiB (nanoda) | ❌ 1.444× |
| tutorial/016_levelComp2 | 12.994 ms | 10.466 ms (nanoda) | ❌ 1.242× | 3.930 MiB | 2.762 MiB (nanoda) | ❌ 1.423× |
| tutorial/017_levelComp3 | 12.954 ms | 10.111 ms (nanoda) | ❌ 1.281× | 4.055 MiB | 2.742 MiB (nanoda) | ❌ 1.479× |
| tutorial/018_levelParams | 28.002 ms | 9.833 ms (nanoda) | ❌ 2.848× | 4.180 MiB | 2.758 MiB (nanoda) | ❌ 1.516× |
| tutorial/019_tut06_bad01 | 16.214 ms | 10.739 ms (nanoda) | ❌ 1.510× | 3.867 MiB | 2.895 MiB (nanoda) | ❌ 1.336× |
| tutorial/020_levelComp4 | 22.379 ms | 11.373 ms (nanoda) | ❌ 1.968× | 3.930 MiB | 2.641 MiB (nanoda) | ❌ 1.488× |
| tutorial/021_levelComp5 | 75.614 ms | 10.644 ms (nanoda) | ❌ 7.104× | 4.180 MiB | 2.641 MiB (nanoda) | ❌ 1.583× |
| tutorial/022_imax1 | 22.967 ms | 11.355 ms (nanoda) | ❌ 2.023× | 4.055 MiB | 2.738 MiB (nanoda) | ❌ 1.481× |
| tutorial/023_imax2 | 24.406 ms | 10.490 ms (nanoda) | ❌ 2.327× | 4.180 MiB | 2.789 MiB (nanoda) | ❌ 1.499× |
| tutorial/024_levelMaxComm | 14.819 ms | 10.283 ms (nanoda) | ❌ 1.441× | 4.305 MiB | 2.633 MiB (nanoda) | ❌ 1.635× |
| tutorial/025_levelMaxAssoc | 16.411 ms | 11.583 ms (nanoda) | ❌ 1.417× | 4.180 MiB | 2.797 MiB (nanoda) | ❌ 1.494× |
| tutorial/026_levelMaxIdem | 13.089 ms | 10.687 ms (nanoda) | ❌ 1.225× | 3.992 MiB | 2.867 MiB (nanoda) | ❌ 1.392× |
| tutorial/027_levelMaxAbsorb | 15.904 ms | 10.204 ms (nanoda) | ❌ 1.559× | 4.180 MiB | 2.801 MiB (nanoda) | ❌ 1.492× |
| tutorial/028_inferVar | 16.148 ms | 11.871 ms (nanoda) | ❌ 1.360× | 4.180 MiB | 2.641 MiB (nanoda) | ❌ 1.583× |
| tutorial/029_defEqLambda | 13.704 ms | 11.253 ms (nanoda) | ❌ 1.218× | 4.055 MiB | 2.805 MiB (nanoda) | ❌ 1.446× |
| tutorial/030_peano1 | 15.359 ms | 9.673 ms (nanoda) | ❌ 1.588× | 4.305 MiB | 2.730 MiB (nanoda) | ❌ 1.577× |
| tutorial/031_peano2 | 12.726 ms | 10.370 ms (nanoda) | ❌ 1.227× | 4.367 MiB | 2.789 MiB (nanoda) | ❌ 1.566× |
| tutorial/032_peano3 | 12.933 ms | 10.678 ms (nanoda) | ❌ 1.211× | 4.242 MiB | 2.742 MiB (nanoda) | ❌ 1.547× |
| tutorial/033_letType | 11.362 ms | 10.194 ms (nanoda) | ❌ 1.115× | 4.180 MiB | 2.758 MiB (nanoda) | ❌ 1.516× |
| tutorial/034_letTypeDep | 12.366 ms | 11.313 ms (nanoda) | ❌ 1.093× | 4.180 MiB | 2.789 MiB (nanoda) | ❌ 1.499× |
| tutorial/035_letRed | 13.002 ms | 9.703 ms (nanoda) | ❌ 1.340× | 4.180 MiB | 2.641 MiB (nanoda) | ❌ 1.583× |
| tutorial/036_empty | 13.273 ms | 10.972 ms (nanoda) | ❌ 1.210× | 4.242 MiB | 2.742 MiB (nanoda) | ❌ 1.547× |
| tutorial/037_boolType | 15.347 ms | 10.835 ms (nanoda) | ❌ 1.416× | 4.305 MiB | 2.867 MiB (nanoda) | ❌ 1.501× |
| tutorial/038_twoBool | 13.681 ms | 10.253 ms (nanoda) | ❌ 1.334× | 4.305 MiB | 2.758 MiB (nanoda) | ❌ 1.561× |
| tutorial/039_andType | 11.606 ms | 10.487 ms (nanoda) | ❌ 1.107× | 4.430 MiB | 2.742 MiB (nanoda) | ❌ 1.615× |
| tutorial/040_prodType | 13.108 ms | 10.837 ms (nanoda) | ❌ 1.210× | 4.305 MiB | 2.797 MiB (nanoda) | ❌ 1.539× |
| tutorial/041_pprodType | 11.280 ms | 10.913 ms (nanoda) | ❌ 1.034× | 4.305 MiB | 2.867 MiB (nanoda) | ❌ 1.501× |
| tutorial/042_pUnitType | 13.566 ms | 10.621 ms (nanoda) | ❌ 1.277× | 4.305 MiB | 2.824 MiB (nanoda) | ❌ 1.524× |
| tutorial/043_eqType | 12.391 ms | 11.212 ms (nanoda) | ❌ 1.105× | 4.305 MiB | 2.641 MiB (nanoda) | ❌ 1.630× |
| tutorial/044_natDef | 12.886 ms | 10.719 ms (nanoda) | ❌ 1.202× | 4.492 MiB | 2.797 MiB (nanoda) | ❌ 1.606× |
| tutorial/045_rbTreeDef | 14.328 ms | 12.026 ms (nano-lean) | ❌ 1.191× | 4.680 MiB | 2.641 MiB (nanoda) | ❌ 1.772× |
| tutorial/046_inductBadNonSort | 12.457 ms | 10.906 ms (nanoda) | ❌ 1.142× | 4.180 MiB | 2.895 MiB (nanoda) | ❌ 1.444× |
| tutorial/047_inductBadNonSort2 | 16.539 ms | 9.635 ms (nanoda) | ❌ 1.717× | 4.055 MiB | 2.895 MiB (nanoda) | ❌ 1.401× |
| tutorial/048_inductLevelParam | 12.094 ms | 10.146 ms (nanoda) | ❌ 1.192× | 3.930 MiB | 2.957 MiB (nanoda) | ❌ 1.329× |
| tutorial/049_inductTooFewParams | 11.388 ms | 10.298 ms (nanoda) | ❌ 1.106× | 3.867 MiB | 2.895 MiB (nanoda) | ❌ 1.336× |
| tutorial/050_inductWrongCtorParams | 13.096 ms | 10.606 ms (con-ron) | ❌ 1.235× | 4.055 MiB | 2.852 MiB (nanoda) | ❌ 1.422× |
| tutorial/051_inductWrongCtorResParams | 10.317 ms | 11.371 ms (con-ron) | ✅ 0.907× | 3.930 MiB | 2.816 MiB (nanoda) | ❌ 1.395× |
| tutorial/052_inductWrongCtorResLevel | 11.252 ms | 9.851 ms (nanoda) | ❌ 1.142× | 3.930 MiB | 2.832 MiB (nanoda) | ❌ 1.388× |
| tutorial/053_inductInIndex | 12.331 ms | 10.827 ms (nanoda) | ❌ 1.139× | 3.930 MiB | 2.816 MiB (nanoda) | ❌ 1.395× |
| tutorial/054_indNeg | 12.314 ms | 10.127 ms (con-ron) | ❌ 1.216× | 3.805 MiB | 2.957 MiB (nanoda) | ❌ 1.287× |
| tutorial/055_reduceCtorParam.mk | 13.418 ms | 10.079 ms (nanoda) | ❌ 1.331× | 4.555 MiB | 2.789 MiB (nanoda) | ❌ 1.633× |
| tutorial/056_reduceCtorType.mk | 14.975 ms | 10.437 ms (nanoda) | ❌ 1.435× | 4.180 MiB | 2.895 MiB (nanoda) | ❌ 1.444× |
| tutorial/057_indNegReducible | 10.694 ms | 10.311 ms (nanoda) | ❌ 1.037× | 3.992 MiB | 2.891 MiB (nanoda) | ❌ 1.381× |
| tutorial/058_predWithTypeField | 11.269 ms | 11.007 ms (nanoda) | ❌ 1.024× | 4.180 MiB | 2.789 MiB (nanoda) | ❌ 1.499× |
| tutorial/059_typeWithTypeField | 10.800 ms | 10.218 ms (nanoda) | ❌ 1.057× | 4.180 MiB | 2.742 MiB (nanoda) | ❌ 1.524× |
| tutorial/060_typeWithTypeFieldPoly | 13.950 ms | 10.409 ms (nanoda) | ❌ 1.340× | 4.305 MiB | 2.660 MiB (nanoda) | ❌ 1.618× |
| tutorial/061_typeWithTooHighTypeField.mk | 14.816 ms | 10.692 ms (con-ron) | ❌ 1.386× | 3.930 MiB | 2.883 MiB (nanoda) | ❌ 1.363× |
| tutorial/062_emptyRec | 14.650 ms | 10.581 ms (nanoda) | ❌ 1.385× | 4.305 MiB | 2.699 MiB (nanoda) | ❌ 1.595× |
| tutorial/063_boolRec | 13.824 ms | 10.587 ms (nanoda) | ❌ 1.306× | 4.305 MiB | 2.641 MiB (nanoda) | ❌ 1.630× |
| tutorial/064_twoBoolRec | 10.953 ms | 10.386 ms (nanoda) | ❌ 1.055× | 4.305 MiB | 2.641 MiB (nanoda) | ❌ 1.630× |
| tutorial/065_andRec | 11.401 ms | 11.002 ms (nanoda) | ❌ 1.036× | 4.305 MiB | 2.660 MiB (nanoda) | ❌ 1.618× |
| tutorial/066_prodRec | 10.991 ms | 12.030 ms (nano-lean) | ✅ 0.914× | 4.289 MiB | 2.742 MiB (nanoda) | ❌ 1.564× |
| tutorial/067_pprodRec | 11.102 ms | 11.541 ms (nanoda) | ✅ 0.962× | 4.242 MiB | 2.789 MiB (nanoda) | ❌ 1.521× |
| tutorial/068_punitRec | 11.480 ms | 10.035 ms (nanoda) | ❌ 1.144× | 4.305 MiB | 2.641 MiB (nanoda) | ❌ 1.630× |
| tutorial/069_eqRec | 11.146 ms | 10.301 ms (nanoda) | ❌ 1.082× | 4.180 MiB | 2.742 MiB (nanoda) | ❌ 1.524× |
| tutorial/070_nRec | 11.164 ms | 10.154 ms (nanoda) | ❌ 1.099× | 4.289 MiB | 2.742 MiB (nanoda) | ❌ 1.564× |
| tutorial/071_rbTreeRef | 11.226 ms | 9.657 ms (nanoda) | ❌ 1.162× | 4.430 MiB | 2.641 MiB (nanoda) | ❌ 1.678× |
| tutorial/072_boolPropRec | 10.790 ms | 10.335 ms (nanoda) | ❌ 1.044× | 4.211 MiB | 2.742 MiB (nanoda) | ❌ 1.536× |
| tutorial/073_BogusRecursor | 10.376 ms | 10.662 ms (nano-lean) | ✅ 0.973× | 4.180 MiB | 2.883 MiB (nanoda) | ❌ 1.450× |
| tutorial/074_existsRec | 12.885 ms | 11.550 ms (nanoda) | ❌ 1.116× | 4.305 MiB | 2.793 MiB (nanoda) | ❌ 1.541× |
| tutorial/075_typeSingletonRecReduction | 11.071 ms | 10.517 ms (nanoda) | ❌ 1.053× | 4.430 MiB | 2.867 MiB (nanoda) | ❌ 1.545× |
| tutorial/076_sortElimPropRec | 11.027 ms | 10.860 ms (nanoda) | ❌ 1.015× | 4.305 MiB | 2.730 MiB (nanoda) | ❌ 1.577× |
| tutorial/077_sortElimProp2Rec | 10.756 ms | 10.952 ms (nanoda) | ✅ 0.982× | 4.555 MiB | 2.742 MiB (nanoda) | ❌ 1.661× |
| tutorial/078_boolRecEqns | 12.102 ms | 10.977 ms (nanoda) | ❌ 1.103× | 4.430 MiB | 2.762 MiB (nanoda) | ❌ 1.604× |
| tutorial/079_prodRecEqns | 10.900 ms | 10.847 ms (nanoda) | ❌ 1.005× | 4.430 MiB | 2.652 MiB (nanoda) | ❌ 1.670× |
| tutorial/080_nRecReduction | 10.761 ms | 13.004 ms (nano-lean) | ✅ 0.828× | 4.430 MiB | 2.730 MiB (nanoda) | ❌ 1.622× |
| tutorial/081_listRecReduction | 10.444 ms | 11.894 ms (nanoda) | ✅ 0.878× | 4.547 MiB | 2.922 MiB (nanoda) | ❌ 1.556× |
| tutorial/082_RBTree.id_spec | 13.364 ms | 11.483 ms (nanoda) | ❌ 1.164× | 4.680 MiB | 3.039 MiB (nanoda) | ❌ 1.540× |
| tutorial/083_And.right | 10.528 ms | 12.405 ms (nanoda) | ✅ 0.849× | 4.242 MiB | 2.758 MiB (nanoda) | ❌ 1.538× |
| tutorial/084_Prod.snd | 12.452 ms | 11.657 ms (nanoda) | ❌ 1.068× | 4.305 MiB | 2.660 MiB (nanoda) | ❌ 1.618× |
| tutorial/085_PProd.snd | 11.195 ms | 12.034 ms (nanoda) | ✅ 0.930× | 4.492 MiB | 2.742 MiB (nanoda) | ❌ 1.638× |
| tutorial/086_PSigma.snd | 10.660 ms | 10.893 ms (nanoda) | ✅ 0.979× | 4.430 MiB | 2.766 MiB (nanoda) | ❌ 1.602× |
| tutorial/087_projOutOfRange | 11.855 ms | 10.050 ms (nanoda) | ❌ 1.180× | 4.430 MiB | 2.812 MiB (nanoda) | ❌ 1.575× |
| tutorial/088_projNotStruct | 11.159 ms | 11.139 ms (nanoda) | ❌ 1.002× | 4.430 MiB | 2.742 MiB (nanoda) | ❌ 1.615× |
| tutorial/089_projProp1 | 10.966 ms | 11.241 ms (nanoda) | ✅ 0.976× | 4.305 MiB | 2.742 MiB (nanoda) | ❌ 1.570× |
| tutorial/090_projProp2 | 10.902 ms | 10.617 ms (nanoda) | ❌ 1.027× | 4.305 MiB | 2.812 MiB (nanoda) | ❌ 1.531× |
| tutorial/091_projProp3 | 11.875 ms | 11.041 ms (nanoda) | ❌ 1.075× | 4.555 MiB | 2.742 MiB (nanoda) | ❌ 1.661× |
| tutorial/092_projProp4 | 11.864 ms | 11.108 ms (nanoda) | ❌ 1.068× | 4.430 MiB | 2.793 MiB (nanoda) | ❌ 1.586× |
| tutorial/093_projProp5 | 13.076 ms | 10.781 ms (nanoda) | ❌ 1.213× | 4.430 MiB | 2.891 MiB (nanoda) | ❌ 1.532× |
| tutorial/094_projProp6 | 12.420 ms | 11.520 ms (nano-lean) | ❌ 1.078× | 4.305 MiB | 2.895 MiB (nanoda) | ❌ 1.487× |
| tutorial/095_projDataIndexRec | 11.456 ms | 10.585 ms (nanoda) | ❌ 1.082× | 4.305 MiB | 2.758 MiB (nanoda) | ❌ 1.561× |
| tutorial/096_projIndexData | 12.203 ms | 11.453 ms (nanoda) | ❌ 1.066× | 4.305 MiB | 2.914 MiB (nanoda) | ❌ 1.477× |
| tutorial/097_projIndexData2 | 14.484 ms | 10.643 ms (nanoda) | ❌ 1.361× | 4.430 MiB | 3.008 MiB (nanoda) | ❌ 1.473× |
| tutorial/098_projRed | 14.113 ms | 11.518 ms (nano-lean) | ❌ 1.225× | 4.430 MiB | 2.652 MiB (nanoda) | ❌ 1.670× |
| tutorial/099_ruleK | 15.319 ms | 10.699 ms (nano-lean) | ❌ 1.432× | 4.430 MiB | 2.801 MiB (nanoda) | ❌ 1.582× |
| tutorial/100_ruleKbad | 13.331 ms | 11.111 ms (nanoda) | ❌ 1.200× | 4.555 MiB | 2.887 MiB (nanoda) | ❌ 1.578× |
| tutorial/101_ruleKAcc | 16.859 ms | 11.197 ms (nanoda) | ❌ 1.506× | 4.555 MiB | 2.895 MiB (nanoda) | ❌ 1.574× |
| tutorial/102_aNatLit | 13.712 ms | 10.950 ms (nanoda) | ❌ 1.252× | 4.305 MiB | 2.742 MiB (nanoda) | ❌ 1.570× |
| tutorial/103_natLitEq | 13.668 ms | 10.643 ms (nanoda) | ❌ 1.284× | 4.305 MiB | 2.867 MiB (nanoda) | ❌ 1.501× |
| tutorial/104_proofIrrelevance | 16.254 ms | 10.686 ms (nanoda) | ❌ 1.521× | 4.430 MiB | 2.789 MiB (nanoda) | ❌ 1.588× |
| tutorial/105_proofIrrelevanceBad | 38.196 ms | 10.799 ms (nanoda) | ❌ 3.537× | 4.242 MiB | 2.895 MiB (nanoda) | ❌ 1.466× |
| tutorial/106_proofIrrelevanceWhnf | 16.698 ms | 10.565 ms (nano-lean) | ❌ 1.580× | 4.305 MiB | 2.758 MiB (nanoda) | ❌ 1.561× |
| tutorial/107_proofIrrelevanceUnderBinder | 16.628 ms | 11.160 ms (nanoda) | ❌ 1.490× | 4.293 MiB | 2.762 MiB (nanoda) | ❌ 1.554× |
| tutorial/108_unitEta1 | 16.697 ms | 11.095 ms (nanoda) | ❌ 1.505× | 4.680 MiB | 2.742 MiB (nanoda) | ❌ 1.707× |
| tutorial/109_unitEta2 | 15.773 ms | 11.332 ms (nanoda) | ❌ 1.392× | 4.555 MiB | 2.758 MiB (nanoda) | ❌ 1.652× |
| tutorial/110_unitEta3 | 12.799 ms | 10.719 ms (nanoda) | ❌ 1.194× | 4.555 MiB | 2.742 MiB (nanoda) | ❌ 1.661× |
| tutorial/111_indexedUnitEta | 12.558 ms | 10.891 ms (nanoda) | ❌ 1.153× | 4.555 MiB | 2.742 MiB (nanoda) | ❌ 1.661× |
| tutorial/112_structEta | 12.246 ms | 11.104 ms (nanoda) | ❌ 1.103× | 4.430 MiB | 2.766 MiB (nanoda) | ❌ 1.602× |
| tutorial/113_indexedStructEta | 12.198 ms | 12.478 ms (nanoda) | ✅ 0.978× | 4.430 MiB | 2.730 MiB (nanoda) | ❌ 1.622× |
| tutorial/114_funEta | 11.741 ms | 11.718 ms (nano-lean) | ❌ 1.002× | 4.242 MiB | 2.789 MiB (nanoda) | ❌ 1.521× |
| tutorial/115_funEtaDep | 13.762 ms | 12.290 ms (nanoda) | ❌ 1.120× | 4.305 MiB | 2.641 MiB (nanoda) | ❌ 1.630× |
| tutorial/116_funEtaBad | 13.168 ms | 11.310 ms (nanoda) | ❌ 1.164× | 4.430 MiB | 2.895 MiB (nanoda) | ❌ 1.530× |
| tutorial/117_reflOccLeft | 12.441 ms | 9.970 ms (nanoda) | ❌ 1.248× | 4.242 MiB | 2.941 MiB (nanoda) | ❌ 1.442× |
| tutorial/118_reflOccInIndex | 13.102 ms | 11.268 ms (nanoda) | ❌ 1.163× | 4.305 MiB | 2.957 MiB (nanoda) | ❌ 1.456× |
| tutorial/119_reduceCtorParamRefl.mk | 11.990 ms | 10.945 ms (nanoda) | ❌ 1.095× | 4.430 MiB | 2.734 MiB (nanoda) | ❌ 1.620× |
| tutorial/120_reduceCtorParamRefl2.mk | 13.518 ms | 9.912 ms (nanoda) | ❌ 1.364× | 4.555 MiB | 2.789 MiB (nanoda) | ❌ 1.633× |
| tutorial/121_rTreeRec | 15.638 ms | 10.456 ms (nanoda) | ❌ 1.496× | 4.305 MiB | 2.770 MiB (nanoda) | ❌ 1.554× |
| tutorial/122_rtreeRecReduction | 13.817 ms | 11.978 ms (nanoda) | ❌ 1.154× | 4.430 MiB | 2.742 MiB (nanoda) | ❌ 1.615× |
| tutorial/123_accRecType | 13.362 ms | 10.989 ms (nanoda) | ❌ 1.216× | 4.430 MiB | 2.742 MiB (nanoda) | ❌ 1.615× |
| tutorial/124_accRecReduction | 15.927 ms | 10.994 ms (nanoda) | ❌ 1.449× | 4.430 MiB | 2.766 MiB (nanoda) | ❌ 1.602× |
| tutorial/125_accRecNoEta | 14.374 ms | 11.351 ms (nanoda) | ❌ 1.266× | 4.430 MiB | 2.891 MiB (nanoda) | ❌ 1.532× |
| tutorial/126_quotMkType | 14.964 ms | 11.079 ms (nanoda) | ❌ 1.351× | 4.293 MiB | 2.801 MiB (nanoda) | ❌ 1.533× |
| tutorial/127_quotIndType | 13.387 ms | 10.379 ms (nanoda) | ❌ 1.290× | 4.238 MiB | 2.789 MiB (nanoda) | ❌ 1.520× |
| tutorial/128_quotLiftType | 13.375 ms | 10.559 ms (nanoda) | ❌ 1.267× | 4.305 MiB | 2.766 MiB (nanoda) | ❌ 1.556× |
| tutorial/129_quotSoundType | 14.764 ms | 10.234 ms (nanoda) | ❌ 1.443× | 4.305 MiB | 2.742 MiB (nanoda) | ❌ 1.570× |
| tutorial/130_quotLiftReduction | 14.115 ms | 10.541 ms (nanoda) | ❌ 1.339× | 4.305 MiB | 2.730 MiB (nanoda) | ❌ 1.577× |
| tutorial/131_quotIndReduction | 12.898 ms | 10.863 ms (nanoda) | ❌ 1.187× | 4.305 MiB | 2.742 MiB (nanoda) | ❌ 1.570× |
| tutorial/132_dup_defs | 14.864 ms | 9.199 ms (nanoda) | ❌ 1.616× | 3.930 MiB | 2.660 MiB (nanoda) | ❌ 1.477× |
| tutorial/133_dup_ind_def | 17.786 ms | 9.931 ms (nanoda) | ❌ 1.791× | 4.055 MiB | 2.664 MiB (nanoda) | ❌ 1.522× |
| tutorial/134_dup_ctor_def | 15.299 ms | 10.277 ms (nanoda) | ❌ 1.489× | 4.055 MiB | 2.758 MiB (nanoda) | ❌ 1.470× |
| tutorial/135_dup_rec_def | 16.815 ms | 9.983 ms (nanoda) | ❌ 1.684× | 4.180 MiB | 2.766 MiB (nanoda) | ❌ 1.511× |
| tutorial/136_misnamed_rec_user | 17.588 ms | 10.923 ms (nanoda) | ❌ 1.610× | 4.055 MiB | 2.793 MiB (nanoda) | ❌ 1.452× |
| tutorial/137_dup_rec_def2 | 15.596 ms | 10.280 ms (nanoda) | ❌ 1.517× | 3.930 MiB | 2.883 MiB (nanoda) | ❌ 1.363× |
| tutorial/138_dup_ctor_rec | 14.714 ms | 10.401 ms (nano-lean) | ❌ 1.415× | 4.117 MiB | 2.555 MiB (nanoda) | ❌ 1.612× |
| tutorial/139_DupConCon | 12.924 ms | 8.464 ms (nanoda) | ❌ 1.527× | 3.930 MiB | 2.617 MiB (nanoda) | ❌ 1.501× |
| tutorial/140_falseFromUnsafe | 16.087 ms | 13.605 ms (nano-lean) | ❌ 1.182× | 4.242 MiB | 4.117 MiB (nano-lean) | ❌ 1.030× |
| tutorial/141_falseFromPartial | 14.029 ms | 10.940 ms (nano-lean) | ❌ 1.282× | 4.180 MiB | 4.039 MiB (nano-lean) | ❌ 1.035× |
