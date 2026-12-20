/-
Copyright (c) 2026 Yuanhe Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, lean-stat-learning-theory, Yuanhe Zhang, Jason D. Lee, Fanghui Liu
Source: https://github.com/YuanheZ/lean-stat-learning-theory
-/
import ReasLib.StatisticalLearning.LeastSquares.L1Regression.L1DesignMatrix
import ReasLib.StatisticalLearning.LeastSquares.Localization

/-!
# Localized Balls for ℓ₁-Constrained Linear Predictors

This file characterizes the localized balls B_n(δ) for ℓ₁-constrained linear predictors
and proves key properties about their parameter space representation.

## Main Definitions

* `l1LocalizedBall`: The localized ball B_n(δ) = {h ∈ H* : ‖h‖_n ≤ δ}

## Main Results

* `l1LocalizedBall_param_bound`: With a feasible center, every function in B_n(δ)
  has a displacement Δ with ‖Δ‖₁ ≤ 2R.
* `zero_mem_l1LocalizedBall`: 0 ∈ B_n(δ) when θ* ∈ B₁^d(R) and δ ≥ 0.

The localized ball lies in the shifted class H*. Its sample image is contained in
the empirical closed ball of radius δ.

-/

open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped InnerProductSpace NNReal ENNReal

namespace LeastSquares

variable {n d : ℕ}

/-! ## Localized Ball for ℓ₁ Regression

The localized ball B_n(δ) in the shifted class H* consists of functions h with ‖h‖_n ≤ δ.
For ℓ₁-constrained predictors, these correspond to parameter differences Δ = θ - θ*.
-/

/-- The localized ball for ℓ₁-constrained linear predictors:
B_n(δ) = {h ∈ H* : ‖h‖_n ≤ δ} where H* = l1ShiftedClass d R θ_star -/
def l1LocalizedBall (d : ℕ) (R δ : ℝ) (θ_star : EuclideanSpace ℝ (Fin d))
    (x : Fin n → EuclideanSpace ℝ (Fin d)) : Set ((EuclideanSpace ℝ (Fin d)) → ℝ) :=
  localizedBall (l1ShiftedClass d R θ_star) δ x

/-- The ℓ₁ localized ball is the localization of the shifted predictor class. -/
lemma l1LocalizedBall_eq_localizedBall (d : ℕ) (R δ : ℝ) (θ_star : EuclideanSpace ℝ (Fin d))
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    l1LocalizedBall d R δ θ_star x = localizedBall (l1ShiftedClass d R θ_star) δ x := rfl

/-- Zero function is in B_n(δ) when θ* ∈ B₁^d(R) and δ ≥ 0 -/
lemma zero_mem_l1LocalizedBall (d : ℕ) {R δ : ℝ} {θ_star : EuclideanSpace ℝ (Fin d)}
    (hθ_star : l1norm θ_star ≤ R) (hδ : 0 ≤ δ) (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    (0 : (EuclideanSpace ℝ (Fin d)) → ℝ) ∈ l1LocalizedBall d R δ θ_star x := by
  constructor
  · exact zero_mem_l1ShiftedClass hθ_star
  · simp only [Pi.zero_apply]
    calc empiricalNorm n (fun _ => 0) = 0 := empiricalNorm_zero n
      _ ≤ δ := hδ

/-- If `l1norm θ_star ≤ R`, every localized predictor is represented by a displacement
`Δ` with ℓ₁ norm at most `2 * R` whose sample predictions have empirical norm at most `δ`. -/
theorem l1LocalizedBall_param_bound {d : ℕ} {R δ : ℝ} {θ_star : EuclideanSpace ℝ (Fin d)}
    (hθ_star : l1norm θ_star ≤ R) {x : Fin n → EuclideanSpace ℝ (Fin d)}
    {h : (EuclideanSpace ℝ (Fin d)) → ℝ} (hh : h ∈ l1LocalizedBall d R δ θ_star x) :
    ∃ Δ : EuclideanSpace ℝ (Fin d), l1norm Δ ≤ 2 * R ∧
      (h = fun y => ⟪Δ, y⟫_ℝ) ∧
      empiricalNorm n (fun i => ⟪Δ, x i⟫_ℝ) ≤ δ := by
  rw [l1LocalizedBall_eq_localizedBall] at hh
  obtain ⟨h_shifted, h_norm⟩ := mem_localizedBall.mp hh
  obtain ⟨Δ, hΔ_norm, hΔ_eq⟩ := l1ShiftedClass_param_bound hθ_star h_shifted
  exact ⟨Δ, hΔ_norm, hΔ_eq, by rw [hΔ_eq] at h_norm; exact h_norm⟩

/-- With a feasible center, a column norm bound, and a nonempty sample, every localized
predictor is represented by a displacement `Δ` with ℓ₁ norm at most `2 * R`. Its sample
predictions have empirical norm at most both `δ` and `l1norm Δ`. -/
theorem l1LocalizedBall_param_empirical_bound {d : ℕ} {R δ : ℝ}
    {θ_star : EuclideanSpace ℝ (Fin d)}
    (hθ_star : l1norm θ_star ≤ R) {x : Fin n → EuclideanSpace ℝ (Fin d)}
    (hcol : columnNormBound x) (hn : 0 < n)
    {h : (EuclideanSpace ℝ (Fin d)) → ℝ} (hh : h ∈ l1LocalizedBall d R δ θ_star x) :
    ∃ Δ : EuclideanSpace ℝ (Fin d), l1norm Δ ≤ 2 * R ∧
      (h = fun y => ⟪Δ, y⟫_ℝ) ∧
      empiricalNorm n (fun i => ⟪Δ, x i⟫_ℝ) ≤ min δ (l1norm Δ) := by
  obtain ⟨Δ, hΔ_bound, hΔ_eq, hΔ_norm⟩ := l1LocalizedBall_param_bound hθ_star hh
  use Δ, hΔ_bound, hΔ_eq
  exact le_min hΔ_norm (empiricalNorm_le_l1norm_of_columnNormBound x Δ hcol hn)

/-- If `l1norm θ ≤ R` and the sample predictions of `θ - θ_star` have empirical norm
at most `δ`, the predictor represented by `θ - θ_star` belongs to the ℓ₁ localized ball. -/
lemma mem_l1LocalizedBall_of_param {d : ℕ} {R δ : ℝ} {θ_star : EuclideanSpace ℝ (Fin d)}
    {x : Fin n → EuclideanSpace ℝ (Fin d)} {θ : EuclideanSpace ℝ (Fin d)}
    (hθ : l1norm θ ≤ R)
    (h_emp : empiricalNorm n (fun i => ⟪θ - θ_star, x i⟫_ℝ) ≤ δ) :
    (fun y => ⟪θ - θ_star, y⟫_ℝ) ∈ l1LocalizedBall d R δ θ_star x := by
  constructor
  · -- Show membership in l1ShiftedClass
    use θ, hθ
  · -- Show empirical norm bound
    exact h_emp

end LeastSquares
