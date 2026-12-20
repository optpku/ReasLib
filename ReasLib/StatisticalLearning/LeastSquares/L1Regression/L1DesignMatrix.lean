/-
Copyright (c) 2026 Yuanhe Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, lean-stat-learning-theory, Yuanhe Zhang, Jason D. Lee, Fanghui Liu
Source: https://github.com/YuanheZ/lean-stat-learning-theory
-/
import ReasLib.StatisticalLearning.LeastSquares.L1Regression.L1ShiftedClass
import ReasLib.StatisticalLearning.LeastSquares.LinearRegression.DesignMatrix

/-!
# Empirical Norm Bounds for ℓ₁ Regression

If the sample size is positive and every design column has Euclidean norm at most √n,
the estimate ‖Xθ‖₂/√n ≤ Σⱼ |θⱼ| · ‖Xⱼ‖₂/√n ≤ ‖θ‖₁ bounds the empirical prediction norm.
A finite ℓ₁ cover of the coefficients then gives empirical coverage with the same centers
and radius.
-/

open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal

namespace LeastSquares

variable {n d : ℕ}

/-- If the sample size is positive and every design column has Euclidean norm at most √n,
the empirical norm of the linear predictor with coefficients `θ` is at most `l1norm θ`. -/
theorem empiricalNorm_le_l1norm_of_columnNormBound (x : Fin n → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d)) (hcol : columnNormBound x) (hn : 0 < n) :
    empiricalNorm n (fun i => @inner ℝ _ _ θ (x i)) ≤ l1norm θ := by
  rw [empiricalNorm_linear]
  have hn_sqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hn_nonneg : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hn_inv_sqrt : (n : ℝ)⁻¹.sqrt = 1 / Real.sqrt n := by
    rw [Real.sqrt_inv n, one_div]
  rw [hn_inv_sqrt, one_div, mul_comm, ← div_eq_mul_inv]
  -- Now we need: ‖Xθ‖ / √n ≤ ‖θ‖₁
  calc ‖designMatrixMul x θ‖ / Real.sqrt n
      ≤ (∑ j, ‖θ j‖ * ‖designMatrixColumn x j‖) / Real.sqrt n := by
        apply div_le_div_of_nonneg_right (designMatrixMul_norm_le_sum x θ)
        exact le_of_lt hn_sqrt_pos
    _ = ∑ j, ‖θ j‖ * (‖designMatrixColumn x j‖ / Real.sqrt n) := by
        rw [Finset.sum_div]
        congr 1
        ext j
        ring
    _ ≤ ∑ j, ‖θ j‖ * 1 := by
        apply Finset.sum_le_sum
        intro j _
        apply mul_le_mul_of_nonneg_left
        · rw [div_le_one hn_sqrt_pos]
          exact hcol j
        · exact norm_nonneg _
    _ = l1norm θ := by simp only [mul_one, l1norm]

/-- Corollary: Under column norm bound, covering in ‖·‖₁ gives covering in ‖·‖_n -/
theorem l1_covering_implies_empirical_covering (x : Fin n → EuclideanSpace ℝ (Fin d))
    (hcol : columnNormBound x) (hn : 0 < n)
    {S : Set (EuclideanSpace ℝ (Fin d))} {T : Finset (EuclideanSpace ℝ (Fin d))} {ε : ℝ}
    (hT : ∀ θ ∈ S, ∃ θ' ∈ T, l1norm (θ - θ') ≤ ε) :
    ∀ θ ∈ S, ∃ θ' ∈ T, empiricalNorm n (fun i => @inner ℝ _ _ (θ - θ') (x i)) ≤ ε := by
  intro θ hθ
  obtain ⟨θ', hθ'_mem, hθ'_dist⟩ := hT θ hθ
  use θ'
  constructor
  · exact hθ'_mem
  · calc empiricalNorm n (fun i => @inner ℝ _ _ (θ - θ') (x i))
        ≤ l1norm (θ - θ') := empiricalNorm_le_l1norm_of_columnNormBound x (θ - θ') hcol hn
      _ ≤ ε := hθ'_dist

end LeastSquares
