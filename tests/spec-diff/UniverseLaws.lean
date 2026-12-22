import SpecForge
/-! Universe level algebra: normalization laws the official kernel identifies,
laws it does not, and semantic laws AITP may decide more completely. -/
set_option debug.skipKernelTC true

/-! ## max: commutative / associative / idempotent / absorption -/
#level_probe good_ul_max_comm.{u,v} : max u v ≟ max v u
#level_probe good_ul_max_assoc1.{u,v,w} : max (max u v) w ≟ max u (max v w)
#level_probe good_ul_max_assoc2.{u,v,w} : max u (max v w) ≟ max (max u v) w
#level_probe good_ul_max_idem.{u} : max u u ≟ u
#level_probe good_ul_max_idem3.{u,v} : max (max u v) (max u v) ≟ max u v
#level_probe good_ul_max_zero_r.{u} : max u 0 ≟ u
#level_probe good_ul_max_zero_l.{u} : max 0 u ≟ u
#level_probe good_ul_max_zero_both : max 0 0 ≟ 0
#level_probe good_ul_max_succ_absorb_r.{u} : max u (u+1) ≟ u+1
#level_probe good_ul_max_succ_absorb_l.{u} : max (u+1) u ≟ u+1
#level_probe good_ul_max_u_max_uv.{u,v} : max u (max u v) ≟ max u v
#level_probe good_ul_max_max_uv_v.{u,v} : max (max u v) v ≟ max u v
#level_probe good_ul_max_max_uv_u.{u,v} : max (max u v) u ≟ max u v
#level_probe good_ul_max_same_succ.{u} : max (u+1) (u+1) ≟ u+1
#level_probe good_ul_max_u2_u1.{u} : max (u+2) (u+1) ≟ u+2
#level_probe good_ul_max_u2_u.{u} : max (u+2) u ≟ u+2
#level_probe good_ul_max_u3_u1.{u} : max (u+3) (u+1) ≟ u+3
#level_probe good_ul_succ_max.{u,v} : max u v + 1 ≟ max (u+1) (v+1)
#level_probe good_ul_max_succ_succ.{u,v} : max (u+1) (v+1) ≟ max v u + 1
#level_probe good_ul_max_succ2_dist.{u,v} : max (u+2) (v+2) ≟ max u v + 2
#level_probe good_ul_max_consts1 : max 1 3 ≟ 3
#level_probe good_ul_max_consts2 : max 3 1 ≟ 3
#level_probe good_ul_max_consts3 : max (max 1 2) 3 ≟ 3
#level_probe good_ul_max_consts4 : max (max 5 2) (max 3 1) ≟ 5
#level_probe good_ul_max_param_const.{u} : max u 7 ≟ max 7 u
#level_probe good_ul_max_param_max.{u,v,w} : max u (max v w) ≟ max (max u w) v
#level_probe good_ul_max_dup4.{u,v} : max (max u u) (max v v) ≟ max u v

/-! ## succ / offset interactions -/
#level_probe good_ul_succ_succ_max.{u,v} : max u v + 2 ≟ max (u+2) (v+2)
#level_probe good_ul_succ_zero : 0+1 ≟ 1
#level_probe good_ul_succ_const : 1+1 ≟ 2
#level_probe good_ul_succ_const2 : 2+1 ≟ 3
#level_probe good_ul_max_offset1.{u} : max (u+1) 1 ≟ u+1
#level_probe good_ul_max_offset2.{u} : max (u+1) 2 ≟ max u 1 + 1
#level_probe good_ul_max_offset3.{u,v} : max (u+1) (v+2) ≟ max u (v+1) + 1

/-! ## imax normalization the official kernel performs -/
#level_probe good_ul_imax_zero_r.{u} : imax u 0 ≟ 0
#level_probe good_ul_imax_zero_l.{u} : imax 0 u ≟ u
#level_probe good_ul_imax_idem.{u} : imax u u ≟ u
#level_probe good_ul_imax_succ_r.{u,v} : imax u (v+1) ≟ max u (v+1)
#level_probe good_ul_imax_succ_l.{u,v} : imax (u+1) (v+1) ≟ max (u+1) (v+1)
#level_probe good_ul_imax_max_succ.{u,v,w} : imax (max u v) (w+1) ≟ max (max u v) (w+1)
#level_probe good_ul_imax_consts1 : imax 2 0 ≟ 0
#level_probe good_ul_imax_consts2 : imax 2 3 ≟ 3
#level_probe good_ul_imax_consts3 : imax 3 2 ≟ 3
#level_probe good_ul_imax_consts4 : imax 0 0 ≟ 0
#level_probe good_ul_imax_consts5 : imax 0 5 ≟ 5
#level_probe good_ul_imax_max_zero.{u,v} : imax (max u v) 0 ≟ 0
#level_probe good_ul_imax_succ_zero.{u} : imax (u+1) 0 ≟ 0
#level_probe good_ul_imax_outer_zero.{u,v} : imax (imax u v) 0 ≟ 0
#level_probe good_ul_imax_u_succu.{u} : imax u (u+1) ≟ u+1
#level_probe either_ul_imax_self_max.{u,v} : imax u (max u v) ≟ max u v
#level_probe good_ul_imax_max_self.{u,v} : imax (max u v) (max u v) ≟ max u v
#level_probe good_ul_max_imax_zero.{u,v} : max (imax u 0) v ≟ v
#level_probe good_ul_max_imax_succ.{u,v} : max (imax u (v+1)) (v+1) ≟ max u (v+1)
#level_probe good_ul_succ_imax_zero.{u} : imax u 0 + 1 ≟ 1

/-! ## semantically equal but beyond official syntactic normalization -/
#level_probe either_ul_max_imax_left.{u,v} : max (imax u v) u ≟ max u v
#level_probe either_ul_imax_dist.{u,v,w} : imax u (max v w) ≟ max (imax u v) (imax u w)
#level_probe either_ul_imax_dist2.{u,v,w} : max (imax u v) (imax u w) ≟ imax u (max v w)
#level_probe either_ul_imax_imax_same.{u,v} : imax u (imax u v) ≟ imax u v
#level_probe either_ul_imax_nest.{u,v,w} : imax u (imax v w) ≟ imax (max u v) w
#level_probe either_ul_imax_max_left.{u,v,w} : max (imax u w) (imax v w) ≟ imax (max u v) w
#level_probe good_ul_imax_imax_succ.{u,v} : imax u (imax v 1) ≟ max u (max v 1)
#level_probe either_ul_imax_swap.{u,v,w} : imax u (imax v w) ≟ imax v (imax u w)
#level_probe good_ul_imax_u_max_v1.{u,v} : imax u (max v 1) ≟ max u (max v 1)
#level_probe good_ul_imax_u_max_v_w_succ.{u,v,w} : imax u (max v w + 1) ≟ max u (max v w + 1)
#level_probe good_ul_imax_max_succ1.{u,v} : imax (max u v) 1 ≟ max (max u v) 1
#level_probe good_ul_imax_max_max1.{u,v,w} : imax (max u v) (max w 1) ≟ max (max u v) (max w 1)
#level_probe good_ul_imax_u_v_max1.{u,v} : imax u (imax v 1) ≟ max u (max v 1)
#level_probe either_ul_max_imax_u_v.{u,v} : max u (imax u v) ≟ max u v
#level_probe bad_ul_imax_max_dist_max.{u,v,w} : max (imax u v) w ≟ imax u (max v w)
#level_probe bad_ul_imax_u_max_vw.{u,v,w} : imax u (max v w) ≟ max u (max v w)

/-! ## genuinely different levels (must be rejected) -/
#level_probe bad_ul_params.{u,v} : u ≟ v
#level_probe bad_ul_succ.{u} : u+1 ≟ u
#level_probe bad_ul_max_one.{u} : max u 1 ≟ u+1
#level_probe bad_ul_imax_vs_max.{u,v} : imax u v ≟ max u v
#level_probe bad_ul_imax_succ_l.{u,v} : imax (u+1) v ≟ max (u+1) v
#level_probe bad_ul_max_imax_right.{u,v} : max (imax u v) v ≟ max u v
#level_probe bad_ul_imax_assoc.{u,v,w} : imax (imax u v) w ≟ imax u (imax v w)
#level_probe bad_ul_imax_comm.{u,v} : imax u v ≟ imax v u
#level_probe bad_ul_lits : max 1 2 ≟ 1
#level_probe bad_ul_imax_inner_succ.{u,v} : imax u (imax v 1) ≟ max u 1
#level_probe bad_ul_imax_self_succ.{u} : imax (u+1) u ≟ u
#level_probe bad_ul_max_vs_u.{u,v} : max u v ≟ u
#level_probe bad_ul_max_vs_v.{u,v} : max u v ≟ v
#level_probe bad_ul_imax_one.{u} : imax u 1 ≟ u+1
#level_probe bad_ul_imax_max_v1.{u,v} : imax u (max v 1) ≟ max u v
#level_probe bad_ul_max_imax_one.{u,v} : max (imax u v) 1 ≟ max u v
#level_probe bad_ul_imax_succ_vs_u.{u,v} : imax u (v+1) ≟ max u v
#level_probe bad_ul_offset.{u,v} : max (u+2) (v+1) ≟ max u v + 2
#level_probe bad_ul_max_succ.{u} : max u (u+2) ≟ u+1
#level_probe bad_ul_imax_u_v_succ.{u,v} : imax u (imax v 1) ≟ max u v
#level_probe good_ul_imax_max_zero_r.{u,v} : imax u (max v 0) ≟ imax u v
#level_probe bad_ul_consts : max 4 5 ≟ max 4 6
#level_probe good_ul_imax_consts6 : imax 3 4 ≟ 4
#level_probe good_ul_imax_consts7 : imax 5 3 ≟ 5
#level_probe bad_ul_zero_succ : 0 ≟ 1
#level_probe bad_ul_succ_comm.{u,v} : u+1 ≟ v+1
#level_probe bad_ul_imax_u_max_v_succ.{u,v} : imax u (max v 1) ≟ max u (v+1)
#level_probe bad_ul_max_max_vs_max.{u,v,w} : max u (max v w) ≟ max u v
