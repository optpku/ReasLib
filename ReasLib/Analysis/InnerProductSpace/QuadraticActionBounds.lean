/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Symmetric
public import Mathlib.Tactic.Linarith

/-! # Bounds on a symmetric linear map from quadratic form bounds -/

public section

open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Two-sided quadratic bounds on a symmetric map give the corresponding
bounds on its action, without any completeness or dimension assumption. -/
theorem LinearMap.IsSymmetric.norm_bounds_of_quadratic
    {T : E →ₗ[ℝ] E} (hT : T.IsSymmetric) {m M : ℝ} (hm : 0 ≤ m) (hM : 0 < M)
    (hl : ∀ x, m * ‖x‖ ^ 2 ≤ ⟪T x, x⟫)
    (hu : ∀ x, ⟪T x, x⟫ ≤ M * ‖x‖ ^ 2)
    (x : E) :
    m * ‖x‖ ≤ ‖T x‖ ∧ ‖T x‖ ≤ M * ‖x‖ := by
  constructor
  · by_cases hx : x = 0
    · simp [hx]
    apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hx)
    rw [mul_assoc, ← sq]
    exact (hl x).trans (real_inner_le_norm _ _)
  · have hpos : 0 ≤ ⟪T (M • x - T x), M • x - T x⟫ :=
      le_trans (mul_nonneg hm (sq_nonneg _)) (hl _)
    have hcross : ⟪T (T x), x⟫ = ‖T x‖ ^ 2 :=
      (hT (T x) x).trans (real_inner_self_eq_norm_sq _)
    rw [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hcross] at hpos
    have hsq : ‖T x‖ ^ 2 ≤ (M * ‖x‖) ^ 2 := by
      apply le_of_mul_le_mul_left _ hM
      linarith only [hpos, hu (T x), mul_le_mul_of_nonneg_left (hu x) (sq_nonneg M)]
    exact le_of_sq_le_sq hsq (mul_nonneg hM.le (norm_nonneg _))
