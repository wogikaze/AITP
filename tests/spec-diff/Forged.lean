import SpecForge
set_option debug.skipKernelTC true

/-! Forged declarations whose level parameters are rewritten after elaboration. -/

theorem good_ul_forge_rename_ok.{u} : Sort u = Sort u := rfl
#forge_type good_ul_forge_rename_ok.{v} : Sort v = Sort v
#forge_value good_ul_forge_rename_ok := Eq.refl (Sort v)

theorem bad_ul_forge_rename_type.{u} : Sort u = Sort u := rfl
#forge_levels bad_ul_forge_rename_type.{v}

theorem bad_ul_forge_rename_value.{u} : Sort u = Sort u := rfl
#forge_levels bad_ul_forge_rename_value.{v}
#forge_value bad_ul_forge_rename_value := Eq.refl (Sort v)

theorem probe_ul_forge_dup_params.{u} : Sort u = Sort u := rfl
#forge_levels probe_ul_forge_dup_params.{u,u}

theorem probe_ul_forge_dup_params_used.{u} : Sort u = Sort u := rfl
#forge_levels probe_ul_forge_dup_params_used.{u,u}

theorem probe_ul_forge_extra_param.{u} : Sort u = Sort u := rfl
#forge_levels probe_ul_forge_extra_param.{u,v}

theorem bad_ul_forge_drop_used.{u} : Sort u = Sort u := rfl
#forge_levels bad_ul_forge_drop_used.{}

theorem good_ul_forge_add_unused.{u} : Sort u = Sort u := rfl
#forge_type good_ul_forge_add_unused.{u,v} : Sort u = Sort u
