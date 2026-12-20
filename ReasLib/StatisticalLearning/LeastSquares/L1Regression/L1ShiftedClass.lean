/-
Copyright (c) 2026 Yuanhe Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, lean-stat-learning-theory, Yuanhe Zhang, Jason D. Lee, Fanghui Liu
Source: https://github.com/YuanheZ/lean-stat-learning-theory
-/
import ReasLib.StatisticalLearning.LeastSquares.L1Regression.L1PredictorClass

/-!
# Shifted ℓ₁-Constrained Class

This file defines the shifted class H* = F - {f*} for ℓ₁-constrained linear predictors
and proves its star-shaped property.

## Main Definitions

* `l1ShiftedClass`: The shifted class H* = {f - f* : f ∈ l1PredictorClass}

## Main Results

* `shiftedClass_eq_l1ShiftedClass`: For any center, `shiftedClass F f*` equals H*.
* `l1ShiftedClass_isStarShaped`: H* is star-shaped when the center belongs to B₁^d(R).
* `l1ShiftedClass_param_bound`: With a feasible center, every function in H* has a
  representing displacement Δ with ‖Δ‖₁ ≤ 2R.

-/

open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal InnerProductSpace

namespace LeastSquares

variable {n d : ℕ}

/-! ## Shifted ℓ₁-Constrained Class

For any center predictor f* = ⟨θ*, ·⟩, the shifted class H* = F - {f*} consists of
functions of the form ⟨Δ, ·⟩ where Δ = θ - θ* for some θ ∈ B₁^d(R).
-/

/-- The translate of the ℓ₁-constrained predictor class by the negative of the
predictor with parameter `θ_star`. Its members are the predictors with parameters
`θ - θ_star` for which the original parameter `θ` has ℓ₁ norm at most `R`. -/
def l1ShiftedClass (d : ℕ) (R : ℝ) (θ_star : EuclideanSpace ℝ (Fin d)) :
    Set ((EuclideanSpace ℝ (Fin d)) → ℝ) :=
  {h | ∃ θ : EuclideanSpace ℝ (Fin d), l1norm θ ≤ R ∧
       h = fun x => ⟪θ - θ_star, x⟫_ℝ}

/-- A function belongs to the shifted class exactly when it is the inner-product
predictor with displacement `θ - θ_star` for some `θ` of ℓ₁ norm at most `R`. -/
lemma mem_l1ShiftedClass_iff {h : (EuclideanSpace ℝ (Fin d)) → ℝ} {R : ℝ}
    {θ_star : EuclideanSpace ℝ (Fin d)} :
    h ∈ l1ShiftedClass d R θ_star ↔
    ∃ θ : EuclideanSpace ℝ (Fin d), l1norm θ ≤ R ∧
      h = fun x => ⟪θ - θ_star, x⟫_ℝ := by
  rfl

/-- The zero function belongs to the shifted class when the center has ℓ₁ norm at most `R`. -/
lemma zero_mem_l1ShiftedClass {R : ℝ} {θ_star : EuclideanSpace ℝ (Fin d)}
    (hθ_star : l1norm θ_star ≤ R) :
    (0 : (EuclideanSpace ℝ (Fin d)) → ℝ) ∈ l1ShiftedClass d R θ_star := by
  use θ_star
  constructor
  · exact hθ_star
  · ext x
    simp only [Pi.zero_apply, sub_self, inner_zero_left]

/-- For any center parameter `θ_star`, translating the ℓ₁-constrained predictor
class by the negative of its center predictor gives the class of predictors
represented by parameter differences `θ - θ_star`. -/
theorem shiftedClass_eq_l1ShiftedClass {R : ℝ} {θ_star : EuclideanSpace ℝ (Fin d)} :
    shiftedClass (l1PredictorClass d R) (fun x => ⟪θ_star, x⟫_ℝ) =
    l1ShiftedClass d R θ_star := by
  ext h
  constructor
  · -- h ∈ shiftedClass → h ∈ l1ShiftedClass
    intro ⟨f, hf_mem, hf_eq⟩
    obtain ⟨θ, hθ_norm, hθ_eq⟩ := hf_mem
    use θ
    constructor
    · exact hθ_norm
    · rw [hf_eq, hθ_eq]
      ext x
      simp only [Pi.sub_apply, inner_sub_left]
  · -- h ∈ l1ShiftedClass → h ∈ shiftedClass
    intro ⟨θ, hθ_norm, hθ_eq⟩
    use fun x => ⟪θ, x⟫_ℝ
    constructor
    · exact ⟨θ, hθ_norm, rfl⟩
    · rw [hθ_eq]
      ext x
      simp only [Pi.sub_apply, inner_sub_left]

/-- The shifted class is star-shaped about zero when the center has ℓ₁ norm at most `R`. -/
theorem l1ShiftedClass_isStarShaped {R : ℝ} {θ_star : EuclideanSpace ℝ (Fin d)}
    (hθ_star : l1norm θ_star ≤ R) :
    IsStarShaped (l1ShiftedClass d R θ_star) := by
  let f_star : EuclideanSpace ℝ (Fin d) → ℝ := fun x => ⟪θ_star, x⟫_ℝ
  have hpreimage : l1ShiftedClass d R θ_star =
      (fun h => h + f_star) ⁻¹' l1PredictorClass d R := by
    rw [← shiftedClass_eq_l1ShiftedClass (θ_star := θ_star)]
    ext h
    change (∃ f ∈ l1PredictorClass d R, h = f - f_star) ↔
      h + f_star ∈ l1PredictorClass d R
    constructor
    · rintro ⟨f, hf, rfl⟩
      simpa only [sub_add_cancel] using hf
    · intro hh
      exact ⟨h + f_star, hh, (add_sub_cancel_right h f_star).symm⟩
  have hconvex : Convex ℝ (l1ShiftedClass d R θ_star) := by
    rw [hpreimage]
    exact (convex_l1PredictorClass d R).translate_preimage_left f_star
  have hzero := zero_mem_l1ShiftedClass hθ_star
  exact (isStarShaped_iff _).2 ⟨hzero, hconvex.starConvex hzero⟩

/-- For a feasible center, scaling any member by a scalar in `[0, 1]` preserves membership. -/
lemma smul_mem_l1ShiftedClass {h : (EuclideanSpace ℝ (Fin d)) → ℝ} {R : ℝ}
    {θ_star : EuclideanSpace ℝ (Fin d)} {α : ℝ}
    (hθ_star : l1norm θ_star ≤ R) (hh : h ∈ l1ShiftedClass d R θ_star)
    (hα_pos : 0 ≤ α) (hα_le : α ≤ 1) :
    α • h ∈ l1ShiftedClass d R θ_star := by
  exact (l1ShiftedClass_isStarShaped hθ_star).smul_mem hh hα_pos hα_le

/-- If the center has ℓ₁ norm at most `R`, every function in the shifted class
is represented by a displacement of ℓ₁ norm at most `2 * R`. -/
lemma l1ShiftedClass_param_bound {R : ℝ} {θ_star : EuclideanSpace ℝ (Fin d)}
    (hθ_star : l1norm θ_star ≤ R) {h : (EuclideanSpace ℝ (Fin d)) → ℝ}
    (hh : h ∈ l1ShiftedClass d R θ_star) :
    ∃ Δ : EuclideanSpace ℝ (Fin d), l1norm Δ ≤ 2 * R ∧
      h = fun x => ⟪Δ, x⟫_ℝ := by
  obtain ⟨θ, hθ_norm, hθ_eq⟩ := hh
  use θ - θ_star
  constructor
  · have hsub : θ - θ_star = θ + (-θ_star) := sub_eq_add_neg θ θ_star
    calc l1norm (θ - θ_star) = l1norm (θ + (-θ_star)) := by rw [hsub]
      _ ≤ l1norm θ + l1norm (-θ_star) := l1norm_add_le _ _
      _ = l1norm θ + l1norm θ_star := by rw [l1norm_neg]
      _ ≤ R + R := add_le_add hθ_norm hθ_star
      _ = 2 * R := by ring
  · exact hθ_eq

/-- The predictor with displacement `Δ` belongs to the shifted class when
the parameter `θ_star + Δ` has ℓ₁ norm at most `R`. -/
lemma mem_l1ShiftedClass_of_delta {R : ℝ} {θ_star : EuclideanSpace ℝ (Fin d)}
    {Δ : EuclideanSpace ℝ (Fin d)}
    (hsum : l1norm (θ_star + Δ) ≤ R) :
    (fun x => ⟪Δ, x⟫_ℝ) ∈ l1ShiftedClass d R θ_star := by
  use θ_star + Δ
  constructor
  · exact hsum
  · ext x
    simp only [add_sub_cancel_left]

/-- If the center has ℓ₁ norm at most `R`, the shifted class is contained in the
class of linear predictors with parameters of ℓ₁ norm at most `2 * R`. -/
lemma l1ShiftedClass_superset {R : ℝ} {θ_star : EuclideanSpace ℝ (Fin d)}
    (hθ_star : l1norm θ_star ≤ R) :
    l1ShiftedClass d R θ_star ⊆
    {h | ∃ Δ : EuclideanSpace ℝ (Fin d), l1norm Δ ≤ 2 * R ∧
         h = fun x => ⟪Δ, x⟫_ℝ} := by
  intro h hh
  exact l1ShiftedClass_param_bound hθ_star hh

end LeastSquares
