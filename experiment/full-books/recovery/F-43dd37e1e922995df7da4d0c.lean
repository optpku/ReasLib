import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap10.Lemma_10_70
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_43dd37e1e922995df7da4d0c

open Lean Elab Term in
elab "recoveryPrivate% " key:str : term => do
  let env ← getEnv
  let requested := key.getString
  let some (name, _) := env.constants.toList.find? (fun (name, _) => name.toString == requested)
    | throwError "Private proof was not found"
  Lean.Meta.mkConstWithFreshMVarLevels name




-- Declarations for this item will be appended below by the statement pipeline.

noncomputable section

section

/- `prompt_add/` is absent in this workspace, so the owner-abstraction review is done against
mathlib and the nearby Chapter 10/11 files.

Domain sampling for this scalar recurrence uses:
- `PosReal` from Definition 6.7 as the chapter's owner for genuinely positive scalar parameters;
- `non_euclidean_gradient_step_decrease_ge_sq_objective_gap` from Lemma 10.69 as the direct
  upstream source of the recurrence in Theorem 10.71; and
- `nonnegative_sequence_le_max_geometric_or_sublinear_of_quadratic_step_recurrence` from
  Chapter 11 as the nearby same-domain sequence-rate lemma.

This item is therefore kept `source-facing`: the public owner is still the plain sequence
`a : ℕ → ℝ`, while the positive recurrence constant is refined to the existing owner `PosReal`
instead of a raw real together with a separate positivity proof. The reciprocal-step estimate
below is derived API, kept private. The chapter's textbook nonnegativity hypothesis is redundant
for this source-facing conclusion, so it is not kept as primitive theorem input. -/


private lemma recovered_0
    {a b : ℝ} {γ : PosReal} (ha : 0 < a) (hb : 0 < b) (hba : b ≤ a)
    (hstep : a - b ≥ (1 / (γ : ℝ)) * a ^ (2 : ℕ)) :
    1 / b - 1 / a ≥ 1 / (γ : ℝ) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap10.Lemma_10_70.0.reciprocal_step_of_quadratic_decrease")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap10.Lemma_10_70.0.reciprocal_step_of_quadratic_decrease") (a := a) (b := b) (γ := γ) (ha := ha) (hb := hb) (hba := hba) (hstep := hstep)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap10.Lemma_10_70.0.reciprocal_step_of_quadratic_decrease") <;> assumption

#print axioms recovered_0

lemma recovered_1
    {a : ℕ → ℝ} {γ : PosReal}
    (hstep : ∀ k : ℕ, a k - a (k + 1) ≥ (1 / (γ : ℝ)) * (a k) ^ (2 : ℕ))
    {k : ℕ} (hk : 1 ≤ k) :
    a k ≤ (γ : ℝ) / (k : ℝ) := by
  first
  | exact _root_.sequence_le_gamma_div_of_step_difference_ge_inv_mul_sq
  | exact _root_.sequence_le_gamma_div_of_step_difference_ge_inv_mul_sq (a := a) (γ := γ) (hstep := hstep) (k := k) (hk := hk)
  | solve | apply _root_.sequence_le_gamma_div_of_step_difference_ge_inv_mul_sq <;> assumption

#print axioms recovered_1
end


end


end Recovery_F_43dd37e1e922995df7da4d0c
