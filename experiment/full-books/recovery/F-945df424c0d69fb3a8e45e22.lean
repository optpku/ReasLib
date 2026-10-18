import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Proposition_2_4
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_945df424c0d69fb3a8e45e22

open Lean Elab Term in
elab "recoveryPrivate% " key:str : term => do
  let env ← getEnv
  let requested := key.getString
  let some (name, _) := env.constants.toList.find? (fun (name, _) => name.toString == requested)
    | throwError "Private proof was not found"
  Lean.Meta.mkConstWithFreshMVarLevels name




-- Declarations for this item will be appended below by the statement pipeline.

noncomputable section

-- Proof sketch: specialize `support_function_eq_indicatorFunction_polarCone` to the nonnegative
-- orthant `Set.Ici (0 : Fin n → ℝ)`. Under the Euclidean identification
-- `dotProductEquiv ℝ (Fin n) : ℝ^n ≃ₗ (ℝ^n)*`, membership in the polar cone is exactly
-- coordinatewise nonpositivity, so the indicator becomes the one of the Euclidean-dual image of
-- `Set.Iic 0`.

private theorem recovered_0 (n : ℕ) :
    polar_cone (Set.Ici (0 : Fin n → ℝ)) =
      dotProductEquiv ℝ (Fin n) '' Set.Iic (0 : Fin n → ℝ) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap02.Proposition_2_4.0.NonnegativeOrthant.polar_cone_nonnegative_orthant_eq_image_nonpositive_orthant")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap02.Proposition_2_4.0.NonnegativeOrthant.polar_cone_nonnegative_orthant_eq_image_nonpositive_orthant") (n := n)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap02.Proposition_2_4.0.NonnegativeOrthant.polar_cone_nonnegative_orthant_eq_image_nonpositive_orthant") <;> assumption

#print axioms recovered_0

theorem recovered_1
    (n : ℕ) :
    support_function (Set.Ici (0 : Fin n → ℝ)) =
      δ_(dotProductEquiv ℝ (Fin n) '' Set.Iic (0 : Fin n → ℝ)) := by
  first
  | exact _root_.NonnegativeOrthant.support_function_eq_indicator_nonpositive
  | exact _root_.NonnegativeOrthant.support_function_eq_indicator_nonpositive (n := n)
  | solve | apply _root_.NonnegativeOrthant.support_function_eq_indicator_nonpositive <;> assumption

#print axioms recovered_1


end


end Recovery_F_945df424c0d69fb3a8e45e22
