import SpecForge
/-!
Universe level equivalence (Lean4Lean: `Level.isEquiv` via normalization,
proved sound w.r.t. the level semantics). `#level_probe` cases are well typed
exactly if `l₁ ≡ l₂`; `good`/`bad` are semantically equal/different levels.
`either` are equal for every assignment but not identified by the official
kernel's normalization, which AITP decides completely (as the arena's
corner-cases/imax-nested-absorption, `outcome: either`).
-/
set_option debug.skipKernelTC true

#level_probe good_lvl_max_comm.{u,v} : max u v ≟ max v u
#level_probe good_lvl_max_assoc.{u,v,w} : max (max u v) w ≟ max u (max v w)
#level_probe good_lvl_max_succ_absorb.{u} : max u (u+1) ≟ u+1
#level_probe good_lvl_max_zero.{u} : max u 0 ≟ u
#level_probe good_lvl_max_idem.{u} : max u u ≟ u
#level_probe good_lvl_imax_zero_right.{u} : imax u 0 ≟ 0
#level_probe good_lvl_imax_zero_left.{u} : imax 0 u ≟ u
#level_probe good_lvl_imax_idem.{u} : imax u u ≟ u
#level_probe good_lvl_imax_succ.{u,v} : imax u (v+1) ≟ max u (v+1)
#level_probe good_lvl_succ_max.{u,v} : max u v + 1 ≟ max (u+1) (v+1)
#level_probe good_lvl_lits : max 1 3 ≟ 3
#level_probe good_lvl_imax_lit : imax 2 0 ≟ 0
#level_probe good_lvl_max_offsets.{u} : max (u+2) (u+1) ≟ u+2
#level_probe bad_lvl_params.{u,v} : u ≟ v
#level_probe bad_lvl_succ.{u} : u+1 ≟ u
#level_probe bad_lvl_max_one.{u} : max u 1 ≟ u+1
#level_probe bad_lvl_imax_vs_max.{u,v} : imax u v ≟ max u v
#level_probe bad_lvl_imax_succ_left.{u,v} : imax (u+1) v ≟ max (u+1) v
#level_probe bad_lvl_max_imax_right.{u,v} : max (imax u v) v ≟ max u v
#level_probe bad_lvl_imax_assoc.{u,v,w} : imax (imax u v) w ≟ imax u (imax v w)
#level_probe bad_lvl_imax_comm.{u,v} : imax u v ≟ imax v u
#level_probe bad_lvl_lits : max 1 2 ≟ 1
#level_probe either_lvl_max_imax_left.{u,v} : max (imax u v) u ≟ max u v
#level_probe either_lvl_imax_dist.{u,v,w} : imax u (max v w) ≟ max (imax u v) (imax u w)
#level_probe either_lvl_imax_imax_same.{u,v} : imax u (imax u v) ≟ imax u v
#level_probe either_lvl_imax_nest.{u,v,w} : imax u (imax v w) ≟ imax (max u v) w
#level_probe either_lvl_imax_max_left.{u,v,w} : max (imax u w) (imax v w) ≟ imax (max u v) w
#level_probe probe_lvl_imax_max_succ.{u,v,w} : imax (max u v) (w+1) ≟ max (max u v) (w+1)
#level_probe bad_lvl_imax_inner_succ.{u,v} : imax u (imax v 1) ≟ max u 1
#level_probe bad_lvl_imax_self_succ.{u} : imax (u+1) u ≟ u
