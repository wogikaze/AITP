import SpecForge
/-! Constructor parameters and results up to definitional equality. -/
set_option debug.skipKernelTC true
universe u

inductive good_param_result_id (α : Type)
  | mk : good_param_result_id (id α)

inductive good_param_result_beta (α : Type)
  | mk : good_param_result_beta ((fun x => x) α)

inductive good_param_result_let (α : Type)
  | mk : good_param_result_let (let x := α; x)

inductive good_param_result_two (α β : Type)
  | mk : good_param_result_two α (id β)

inductive good_param_domain_id (α : id Type)
  | mk : good_param_domain_id α

inductive good_param_domain_sort (α : Sort 1)
  | mk : good_param_domain_sort α

inductive good_param_domain_beta (α : (fun x => x) Type)
  | mk : good_param_domain_beta α

-- The constructor parameter telescope may differ from the inductive's only
-- definitionally.
inductive good_param_domain_diff (α : id Type)
  | mk : good_param_domain_diff α
#forge_type good_param_domain_diff.mk : (α : Type) → good_param_domain_diff α

inductive bad_param_result_under_binder (α : Type)
  | mk : bad_param_result_under_binder (id α)
#forge_type bad_param_result_under_binder.mk :
  (α : Type) → bad_param_result_under_binder (id α)

-- A parameter that only appears in the constructor result after a beta step.
inductive good_param_result_app (α : Type) (β : Type)
  | mk : good_param_result_app ((fun _ => α) β) β
