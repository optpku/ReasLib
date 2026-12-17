/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Variation of full column rank least-squares solutions

Comparing the two orthogonality equations directly gives a bound without
differentiating a matrix inverse or choosing coordinates.
-/

public section

namespace LeastSquares

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem fitted_norm_le {A : E →L[ℝ] F} {b : F} {x : E}
    (h : ∀ v, inner ℝ (A v) (b - A x) = 0) :
    ‖A x‖ ≤ ‖b‖ ∧ ‖b - A x‖ ≤ ‖b‖ := by
  have hs : ‖b‖ ^ 2 = ‖A x‖ ^ 2 + ‖b - A x‖ ^ 2 := by
    have ht := norm_add_sq_real (A x) (b - A x)
    rw [h x, add_sub_cancel] at ht
    linarith only [ht]
  exact ⟨le_of_sq_le_sq (by nlinarith) (norm_nonneg _),
    le_of_sq_le_sq (by nlinarith) (norm_nonneg _)⟩

/-- A perturbation estimate in terms of the operator difference and data
difference. The range may move and the original residual need not vanish. -/
theorem solution_change_le {A B : E →L[ℝ] F} {b c : F} {x y : E} {U : ℝ}
    (hU : 0 ≤ U) (hA : ∀ v, ‖v‖ ≤ U * ‖A v‖) (hB : ∀ v, ‖v‖ ≤ U * ‖B v‖)
    (hx : ∀ v, inner ℝ (A v) (b - A x) = 0)
    (hy : ∀ v, inner ℝ (B v) (c - B y) = 0) :
    ‖y - x‖ ≤ U * (‖c - b‖ + 2 * U * ‖b‖ * ‖B - A‖) := by
  let w := B (y - x)
  obtain ⟨hfit, hres⟩ := fitted_norm_le hx
  have hnorm : ‖x‖ ≤ U * ‖b‖ := (hA x).trans (mul_le_mul_of_nonneg_left hfit hU)
  have hsub : ‖y - x‖ ≤ U * ‖w‖ := hB _
  refine hsub.trans (mul_le_mul_of_nonneg_left ?_ hU)
  rcases eq_or_lt_of_le (norm_nonneg w) with he|he
  · rw [← he]
    positivity
  have hid : ‖w‖ ^ 2 = inner ℝ w (c - b) -
      inner ℝ w ((B - A) x) + inner ℝ ((B - A) (y - x)) (b - A x) := by
    have hw : w = B y - B x := map_sub _ _ _
    have h1 : inner ℝ w (c - B y) = 0 := hy _
    have h2 := hx (y - x)
    rw [← real_inner_self_eq_norm_sq, sub_apply,
      sub_apply, inner_sub_left, h2, sub_zero]
    change inner ℝ w w = _ - _ + inner ℝ w _
    rw [inner_sub_right] at h1
    rw [inner_sub_right, inner_sub_right, inner_sub_right]
    conv_lhs => arg 3; rw [hw]
    rw [inner_sub_right]
    linarith only [h1]
  have h1 := (abs_le.mp (abs_real_inner_le_norm w (c - b))).2
  have h2 := (abs_le.mp ((abs_real_inner_le_norm w ((B - A) x)).trans
    (mul_le_mul_of_nonneg_left (((B - A).le_opNorm x).trans
      (mul_le_mul_of_nonneg_left hnorm (norm_nonneg _))) (norm_nonneg _)))).1
  have h3 := (abs_le.mp ((abs_real_inner_le_norm ((B - A) (y - x)) (b - A x)).trans
    (mul_le_mul (((B - A).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left hsub (norm_nonneg _))) hres (norm_nonneg _) (by positivity)))).2
  apply le_of_mul_le_mul_left _ he
  linarith only [hid, h1, h2, h3]

end LeastSquares
