/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Matrix.WeightedGram
public import ReasLib.Analysis.Matrix.EuclideanSeminorm
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.LinearAlgebra.Matrix.Trace
import ReasLib.Analysis.Matrix.EuclideanAction

/-!
# Dual norms from positive-definite weighted Gram matrices

If a positive-definite matrix is the Gram sum of a family of vectors with
simplex weights, the weighted mean of their squared induced dual norms
equals the ambient dimension. The identity follows by multiplying the
Gram sum by its inverse and taking the trace. Consequently, a common
upper bound on the dual norms must have square at least the dimension.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course* (2004), Chapter 7.
-/

public section

noncomputable section

open scoped Matrix PositiveDefMatrixNorm

namespace Matrix

variable {m n : ℕ}

/-- If a positive-definite matrix `G` is the weighted Gram matrix of a vector family with
simplex weights, left multiplication of the weighted Gram matrix by `G⁻¹` gives the identity. -/
theorem inv_mul_weightedGram_eq_one
    (a : Fin m → EuclideanSpace ℝ (Fin n)) (weights : Convexity.StdSimplex ℝ (Fin m))
    (G : {A : Matrix (Fin n) (Fin n) ℝ // A.PosDef})
    (hG : G.1 = weightedGram a weights.weights) :
    G.1⁻¹ * weightedGram a weights.weights = 1 := by
  rw [← hG]
  exact Matrix.nonsing_inv_mul G.1 ((Matrix.isUnit_iff_isUnit_det G.1).mp G.2.isUnit)

/-- Tracing the product of the inverse of a positive-definite matrix `G` with the rank-one
matrix `aᵢ aᵢᵀ` gives the squared dual norm induced by `G` at `aᵢ`. -/
theorem trace_inv_mul_vecMulVec_eq_dualNorm_sq
    (a : Fin m → EuclideanSpace ℝ (Fin n))
    (G : {A : Matrix (Fin n) (Fin n) ℝ // A.PosDef}) (i : Fin m) :
    Matrix.trace (G.1⁻¹ * Matrix.vecMulVec (a i) (a i)) = ‖a i‖[G,*] ^ (2 : ℕ) := by
  have hnonneg : 0 ≤ inner ℝ (a i) (G.1⁻¹.toEuclideanLin (a i)) := by
    rw [Matrix.inner_toEuclideanLin_eq_dotProduct_mulVec]
    exact G.2.inv.posSemidef.dotProduct_mulVec_nonneg (a i).ofLp
  rw [Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm,
    positiveDefMatrixNorm_dualNorm_eq_sqrt_inner_inv, Real.sq_sqrt hnonneg]
  exact (Matrix.inner_toEuclideanLin_eq_dotProduct_mulVec G.1⁻¹ (a i)).symm

/-- If a positive-definite matrix is represented by a simplex-weighted Gram sum, the ambient
dimension is the simplex-weighted sum of the squared induced dual norms of the vectors. -/
theorem dim_eq_sum_weights_mul_dualNorm_sq
    (a : Fin m → EuclideanSpace ℝ (Fin n)) (weights : Convexity.StdSimplex ℝ (Fin m))
    (G : {A : Matrix (Fin n) (Fin n) ℝ // A.PosDef})
    (hG : G.1 = weightedGram a weights.weights) :
    (n : ℝ) = ∑ i : Fin m, weights.weights i * ‖a i‖[G,*] ^ (2 : ℕ) := by
  have htrace := congrArg Matrix.trace (inv_mul_weightedGram_eq_one a weights G hG)
  calc
    (n : ℝ) = Matrix.trace (G.1⁻¹ * weightedGram a weights.weights) := by
      simpa [Matrix.trace_one] using htrace.symm
    _ = ∑ i : Fin m, weights.weights i * ‖a i‖[G,*] ^ (2 : ℕ) := by
      simp only [weightedGram, Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum,
        Matrix.trace_smul, smul_eq_mul, trace_inv_mul_vecMulVec_eq_dualNorm_sq a G]

/-- If the simplex-weighted sum of the squared induced dual norms equals the ambient dimension
and each vector has induced dual norm at most `r`, the dimension is at most `r²`. -/
theorem dim_le_sq_of_dualNorm_le
    (a : Fin m → EuclideanSpace ℝ (Fin n)) (weights : Convexity.StdSimplex ℝ (Fin m))
    (G : {A : Matrix (Fin n) (Fin n) ℝ // A.PosDef})
    (htrace : (n : ℝ) = ∑ i : Fin m, weights.weights i * ‖a i‖[G,*] ^ (2 : ℕ))
    {r : ℝ} (hr : ∀ i : Fin m, ‖a i‖[G,*] ≤ r) :
    (n : ℝ) ≤ r ^ (2 : ℕ) := by
  have hdual_nonneg (i : Fin m) : 0 ≤ ‖a i‖[G,*] := by
    rw [positiveDefMatrixNorm_dualNorm_eq_sqrt_inner_inv]
    exact Real.sqrt_nonneg _
  obtain ⟨i₀⟩ := weights.nonempty
  have hr_nonneg : 0 ≤ r := (hdual_nonneg i₀).trans (hr i₀)
  have hweights_total : ∑ i : Fin m, weights.weights i = 1 := by
    simpa [Finsupp.sum_fintype] using weights.total
  calc
    (n : ℝ) = ∑ i : Fin m, weights.weights i * ‖a i‖[G,*] ^ (2 : ℕ) := htrace
    _ ≤ ∑ i : Fin m, weights.weights i * r ^ (2 : ℕ) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      exact mul_le_mul_of_nonneg_left
        ((sq_le_sq₀ (hdual_nonneg i) hr_nonneg).2 (hr i)) (weights.weights_nonneg i)
    _ = (∑ i : Fin m, weights.weights i) * r ^ (2 : ℕ) := by rw [Finset.sum_mul]
    _ = r ^ (2 : ℕ) := by rw [hweights_total, one_mul]

end Matrix
