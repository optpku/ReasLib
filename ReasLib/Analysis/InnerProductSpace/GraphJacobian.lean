/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, ReasBook, Yifan Bai, Wanli Ma, Zichen Wang
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.NormDet

import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Jacobians of graph linear maps

The identity on the horizontal coordinates gives a norm lower bound. The norm determinant
can be computed from the vertical slopes or from a signed normal coordinate.
-/

public section

noncomputable section

/-- The horizontal identity in a graph derivative makes it expanding. -/
lemma ContinuousLinearMap.norm_le_of_graph_coordinates {n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    (i : Fin (n + 1))
    (hcoord : ∀ v j, A v (i.succAbove j) = v j) (v : EuclideanSpace ℝ (Fin n)) :
    ‖v‖ ≤ ‖A v‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_succAbove _ i]
  simp only [hcoord]
  exact le_add_of_nonneg_left (sq_nonneg _)

/-- The Gram determinant of a graph derivative is one plus its squared slope. -/
lemma ContinuousLinearMap.normDet_sq_of_graph_coordinates {n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    (i : Fin (n + 1))
    (hcoord : ∀ v j, A v (i.succAbove j) = v j) :
    A.normDet ^ 2 = 1 + ∑ j : Fin n, (A (EuclideanSpace.single j 1) i) ^ 2 := by
  classical
  let a : Fin n → ℝ := fun j ↦ A (EuclideanSpace.single j 1) i
  have hgram : Matrix.gram ℝ (fun j ↦ A (EuclideanSpace.basisFun (Fin n) ℝ j)) =
      1 + Matrix.replicateCol Unit a * Matrix.replicateRow Unit a := by
    ext j k
    simp only [Matrix.gram_apply, EuclideanSpace.basisFun_apply]
    change (∑ l : Fin (n + 1), A (EuclideanSpace.single k 1) l *
      A (EuclideanSpace.single j 1) l) = _
    rw [Fin.sum_univ_succAbove _ i]
    simp only [hcoord, PiLp.single_apply, Matrix.add_apply, Matrix.one_apply,
      Matrix.mul_apply, Matrix.replicateCol_apply, Matrix.replicateRow_apply]
    by_cases hjk : j = k
    · subst k
      simp [a, mul_comm, add_comm]
    · simp [hjk, Ne.symm hjk, a, mul_comm]
  have hsq : A.normDet ^ 2 =
      (Matrix.gram ℝ (fun j ↦ A (EuclideanSpace.basisFun (Fin n) ℝ j))).det := by
    simpa using A.toLinearMap.normDet_sq_eq_det_gram (EuclideanSpace.basisFun (Fin n) ℝ)
  rw [hsq, hgram, Matrix.det_one_add_replicateCol_mul_replicateRow]
  simp [a, dotProduct, pow_two]

/-- Express the graph Jacobian using a nonzero normal coordinate. -/
lemma ContinuousLinearMap.normDet_eq_normal_ratio {n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    (i : Fin (n + 1)) (N : EuclideanSpace ℝ (Fin (n + 1))) (σ : ℝ)
    (hcoord : ∀ v j, A v (i.succAbove j) = v j)
    (htangent : ∀ j, N (i.succAbove j) + N i * A (EuclideanSpace.single j 1) i = 0)
    (hσ : σ ^ 2 = 1) (hpos : 0 < σ * N i) :
    A.normDet = ‖N‖ / (σ * N i) := by
  have hNsq : ‖N‖ ^ 2 = N i ^ 2 +
      ∑ j : Fin n, N i ^ 2 * (A (EuclideanSpace.single j 1) i) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succAbove _ i]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    have hj : N (i.succAbove j) = -(N i * A (EuclideanSpace.single j 1) i) := by
      linarith [htangent j]
    rw [hj]
    ring
  rw [← Finset.mul_sum] at hNsq
  have hs : (A.normDet * (σ * N i)) ^ 2 = ‖N‖ ^ 2 := by
    rw [mul_pow, mul_pow, hσ, one_mul, ContinuousLinearMap.normDet_sq_of_graph_coordinates A i hcoord, hNsq]
    ring
  apply (eq_div_iff hpos.ne').mpr
  exact (sq_eq_sq₀ (mul_nonneg A.toLinearMap.normDet_nonneg hpos.le) (norm_nonneg N)).mp hs
