/-
Copyright (c) 2026 Yuanhe Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, lean-stat-learning-theory, Yuanhe Zhang, Jason D. Lee, Fanghui Liu
Source: https://github.com/YuanheZ/lean-stat-learning-theory
-/
import ReasLib.StatisticalLearning.LeastSquares.LinearRegression.LinearPredictorClass

/-!
# Design Matrix Operations

This file defines design matrix multiplication, design columns, and the column norm bound.
It relates the design action to empirical norms and bounds its Euclidean norm by a weighted sum
of column norms.

## Main Definitions

* `designMatrixMul`: The design matrix multiplication X maps θ ∈ ℝ^d to (⟨θ, x₁⟩, ..., ⟨θ, xₙ⟩) ∈ ℝ^n
* `designMatrixLinearMap`: The design matrix as a linear map
* `designMatrixColumn`: A column as a Euclidean sample vector
* `columnNormBound`: Every column has Euclidean norm at most √n

## Main Results

* `designMatrixMul_apply`: The design matrix applied to θ gives inner products at each sample point
* `designMatrixMul_add`: Design matrix multiplication is additive
* `designMatrixMul_smul`: Design matrix multiplication is scalar-multiplicative
* `empiricalNorm_linear_sq`: The squared empirical norm of a linear predictor equals n⁻¹‖Xθ‖₂²
* `empiricalNorm_linear`: The empirical norm of a linear predictor in terms of the design matrix

-/

open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal

namespace LeastSquares

variable {n d : ℕ}

/-! ## Connection Between Empirical Norm and Euclidean Norm

For g(·) = ⟨u, ·⟩ with design points x₁, ..., xₙ represented by matrix X,
the empirical norm is ‖g‖_n = √(n⁻¹)‖Xu‖₂. For the empty sample, the real inverse
of the sample size is zero, so the scaling factor is also zero.
-/

/-- The design matrix multiplication: X maps θ ∈ ℝ^d to (⟨θ, x₁⟩, ..., ⟨θ, xₙ⟩) ∈ ℝ^n.
We use WithLp.equiv to properly convert between Fin n → ℝ and EuclideanSpace ℝ (Fin n). -/
noncomputable def designMatrixMul (x : Fin n → EuclideanSpace ℝ (Fin d)) (θ : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin n) :=
  (WithLp.equiv 2 (Fin n → ℝ)).symm (fun i => @inner ℝ _ _ θ (x i))

/-- The design matrix applied to θ gives inner products at each sample point -/
lemma designMatrixMul_apply (x : Fin n → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    (designMatrixMul x θ) i = @inner ℝ _ _ θ (x i) := rfl

/-- Design matrix multiplication is additive in the coefficient vector. -/
lemma designMatrixMul_add (x : Fin n → EuclideanSpace ℝ (Fin d))
    (θ₁ θ₂ : EuclideanSpace ℝ (Fin d)) :
    designMatrixMul x (θ₁ + θ₂) = designMatrixMul x θ₁ + designMatrixMul x θ₂ := by
  ext i
  simp only [designMatrixMul, inner_add_left]
  rfl

/-- Design matrix multiplication commutes with real scalar multiplication of the coefficient
vector. -/
lemma designMatrixMul_smul (x : Fin n → EuclideanSpace ℝ (Fin d))
    (c : ℝ) (θ : EuclideanSpace ℝ (Fin d)) :
    designMatrixMul x (c • θ) = c • designMatrixMul x θ := by
  ext i
  simp only [designMatrixMul, inner_smul_left, RCLike.conj_to_real]
  rfl

/-- The design matrix multiplication as a linear map from ℝ^d to ℝ^n. -/
noncomputable def designMatrixLinearMap (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun := designMatrixMul x
  map_add' := designMatrixMul_add x
  map_smul' := designMatrixMul_smul x

/-- The squared empirical norm of a linear predictor equals the squared Euclidean norm of
its design matrix evaluations scaled by the inverse sample size. -/
lemma empiricalNorm_linear_sq (x : Fin n → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d)) :
    (empiricalNorm n (fun i => @inner ℝ _ _ θ (x i)))^2 =
    (n : ℝ)⁻¹ * ‖designMatrixMul x θ‖^2 := by
  simp only [empiricalNorm_sq, EuclideanSpace.real_norm_sq_eq, designMatrixMul_apply]

/-- The empirical norm of a linear predictor equals the Euclidean norm of its design matrix
evaluations scaled by the square root of the inverse sample size. -/
lemma empiricalNorm_linear (x : Fin n → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d)) :
    empiricalNorm n (fun i => @inner ℝ _ _ θ (x i)) =
    (n : ℝ)⁻¹.sqrt * ‖designMatrixMul x θ‖ := by
  exact empiricalNorm_eq_scaled_euclideanNorm n (fun i => @inner ℝ _ _ θ (x i))

/-! ## Design Columns and Column Norm Bounds

The design matrix X has its columns normalized such that ‖Xⱼ‖₂ ≤ √n for all j ∈ [d].
This condition is common in high-dimensional statistics.
-/

/-- Column j of the design matrix: (X_j)_i = (x_i)_j -/
noncomputable def designMatrixColumn (x : Fin n → EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    EuclideanSpace ℝ (Fin n) :=
  (WithLp.equiv 2 (Fin n → ℝ)).symm (fun i => (x i) j)

/-- The column norm bound condition: ∀ j, ‖X_j‖₂ ≤ √n -/
def columnNormBound (x : Fin n → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ j : Fin d, ‖designMatrixColumn x j‖ ≤ Real.sqrt n

/-- The squared norm of column j equals Σᵢ (xᵢ)ⱼ² -/
lemma designMatrixColumn_norm_sq (x : Fin n → EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    ‖designMatrixColumn x j‖^2 = ∑ i : Fin n, ((x i) j)^2 := by
  unfold designMatrixColumn
  rw [EuclideanSpace.norm_sq_eq]
  congr 1
  ext i
  simp only [Real.norm_eq_abs, sq_abs]
  rfl

/-- Coordinate `i` of design column `j` equals coordinate `j` of sample row `x i`. -/
lemma designMatrixColumn_apply (x : Fin n → EuclideanSpace ℝ (Fin d)) (j : Fin d) (i : Fin n) :
    (designMatrixColumn x j) i = (x i) j := rfl

/-- Design matrix applied to θ at index i can be expressed using columns -/
lemma designMatrixMul_apply_sum_columns (x : Fin n → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    (designMatrixMul x θ) i = ∑ j, θ j * (designMatrixColumn x j) i := by
  rw [designMatrixMul_apply]
  have h_inner : ∀ a b : ℝ, inner ℝ a b = a * b := by
    intro a b
    change b * star a = a * b
    simp [mul_comm]
  simp [PiLp.inner_apply, designMatrixColumn_apply, mul_comm]

/-- The design matrix multiplication can be written as Σⱼ θⱼ · Xⱼ -/
lemma designMatrixMul_eq_sum_columns (x : Fin n → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d)) :
    designMatrixMul x θ = ∑ j : Fin d, (θ j) • designMatrixColumn x j := by
  ext i
  rw [designMatrixMul_apply_sum_columns]
  -- Show: ∑ j, θ j * (designMatrixColumn x j) i = (∑ j, θ j • designMatrixColumn x j) i
  -- (∑ j, c_j • v_j) i = ∑ j, c_j * v_j i  for EuclideanSpace
  conv_rhs => rw [WithLp.ofLp_sum, Finset.sum_apply]
  simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]

/-- Key triangle inequality for design matrix multiplication:
‖Xθ‖₂ ≤ Σⱼ |θⱼ| · ‖Xⱼ‖₂ -/
lemma designMatrixMul_norm_le_sum (x : Fin n → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d)) :
    ‖designMatrixMul x θ‖ ≤ ∑ j : Fin d, ‖θ j‖ * ‖designMatrixColumn x j‖ := by
  rw [designMatrixMul_eq_sum_columns]
  calc ‖∑ j, (θ j) • designMatrixColumn x j‖
      ≤ ∑ j, ‖(θ j) • designMatrixColumn x j‖ := norm_sum_le _ _
    _ = ∑ j, ‖θ j‖ * ‖designMatrixColumn x j‖ := by
        congr 1
        ext j
        rw [norm_smul, Real.norm_eq_abs]

/-- Trivial column norm bound: all columns have norm ≤ √n when n = 0 -/
lemma columnNormBound_of_n_eq_zero (x : Fin 0 → EuclideanSpace ℝ (Fin d)) :
    columnNormBound x := by
  intro j
  unfold designMatrixColumn
  rw [EuclideanSpace.norm_eq]
  simp only [Fintype.sum_empty, Real.sqrt_zero]
  exact Real.sqrt_nonneg _

/-! ## Design Matrix Range and Rank -/

/-- The range of the design matrix as a set in EuclideanSpace -/
def designMatrixRange (n d : ℕ) (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  Set.range (designMatrixMul x)

/-- The design matrix range as a submodule -/
noncomputable def designMatrixRangeSubmodule (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  LinearMap.range (designMatrixLinearMap x)

/-- When the design matrix has full column rank, the range is d-dimensional -/
lemma designMatrixRange_finrank_eq_of_injective
    (x : Fin n → EuclideanSpace ℝ (Fin d))
    (hinj : Function.Injective (designMatrixMul x)) :
    Module.finrank ℝ (designMatrixRangeSubmodule x) = d := by
  unfold designMatrixRangeSubmodule
  have hlinear_inj : Function.Injective (designMatrixLinearMap x) := hinj
  rw [LinearMap.finrank_range_of_inj hlinear_inj]
  simp only [finrank_euclideanSpace, Fintype.card_fin]

/-! ### Design Matrix Rank

The rank of the design matrix is the dimension of its range. This generalizes
the full-rank assumption to arbitrary matrices. -/

/-- The rank of the design matrix: dim(range(X)) -/
noncomputable def designMatrixRank (x : Fin n → EuclideanSpace ℝ (Fin d)) : ℕ :=
  Module.finrank ℝ (designMatrixRangeSubmodule x)

/-- Rank is at most d (the column dimension) -/
lemma designMatrixRank_le_d (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    designMatrixRank x ≤ d := by
  unfold designMatrixRank designMatrixRangeSubmodule
  calc Module.finrank ℝ (LinearMap.range (designMatrixLinearMap x))
      ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := LinearMap.finrank_range_le _
    _ = d := by simp only [finrank_euclideanSpace, Fintype.card_fin]

/-- The design matrix has rank `d` when its action on coefficients is injective. -/
lemma designMatrixRank_eq_d_of_injective (x : Fin n → EuclideanSpace ℝ (Fin d))
    (hinj : Function.Injective (designMatrixMul x)) :
    designMatrixRank x = d := by
  unfold designMatrixRank
  exact designMatrixRange_finrank_eq_of_injective x hinj

/-- Rank is positive iff range is nontrivial (i.e., ∃ θ, Xθ ≠ 0) -/
lemma designMatrixRank_pos_iff (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    0 < designMatrixRank x ↔ ∃ θ, designMatrixMul x θ ≠ 0 := by
  unfold designMatrixRank designMatrixRangeSubmodule
  rw [Module.finrank_pos_iff]
  -- Nontrivial (range X) ↔ ∃ θ, Xθ ≠ 0
  constructor
  · -- Nontrivial (range X) → ∃ θ, Xθ ≠ 0
    intro hnt
    obtain ⟨v, hv_ne⟩ := @exists_ne _ hnt 0
    obtain ⟨θ, hθ_eq⟩ := LinearMap.mem_range.mp v.prop
    use θ
    intro h
    apply hv_ne
    apply Subtype.ext
    simp only [Submodule.coe_zero]
    rw [← hθ_eq]
    exact h
  · -- ∃ θ, Xθ ≠ 0 → Nontrivial (range X)
    intro ⟨θ, hθ⟩
    refine ⟨⟨designMatrixLinearMap x θ, LinearMap.mem_range_self _ θ⟩, 0, ?_⟩
    intro h
    apply hθ
    exact Subtype.ext_iff.mp h

/-- The range submodule is nontrivial when rank is positive -/
lemma designMatrixRangeSubmodule_ne_bot_of_rank_pos (x : Fin n → EuclideanSpace ℝ (Fin d))
    (hr : 0 < designMatrixRank x) :
    designMatrixRangeSubmodule x ≠ ⊥ := by
  rw [designMatrixRank_pos_iff] at hr
  obtain ⟨θ, hθ⟩ := hr
  intro h
  apply hθ
  have hmem : designMatrixMul x θ ∈ designMatrixRangeSubmodule x := by
    unfold designMatrixRangeSubmodule
    exact LinearMap.mem_range_self _ θ
  rw [h] at hmem
  exact (Submodule.mem_bot ℝ).mp hmem

/-- The restriction of designMatrixMul to its range as a linear equivalence when injective -/
noncomputable def designMatrixEquiv (x : Fin n → EuclideanSpace ℝ (Fin d))
    (hinj : Function.Injective (designMatrixMul x)) :
    EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] designMatrixRangeSubmodule x :=
  LinearEquiv.ofInjective (designMatrixLinearMap x) hinj

/-- Every design matrix output belongs to the set-valued range of the design matrix. -/
lemma designMatrixMul_mem_range (x : Fin n → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d)) :
    designMatrixMul x θ ∈ designMatrixRange n d x := by
  unfold designMatrixRange
  exact ⟨θ, rfl⟩

end LeastSquares
