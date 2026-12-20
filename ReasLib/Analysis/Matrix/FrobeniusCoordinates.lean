/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import ReasLib.Analysis.Matrix.FrobeniusTrace
public import ReasLib.LinearAlgebra.Matrix.Conjugation
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Tactic.NormNum

/-!
# Euclidean coordinates for the Frobenius norm

Flattening a finite real matrix into its row-column coordinates gives a real
linear isometric equivalence with Euclidean space. The coordinate inner
product with itself computes the squared Frobenius norm. If two distinct
matrices have the same Frobenius distance from a third matrix, their midpoint
is strictly closer to it.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming* (2006), Chapter 5 (least-change midpoint argument).
-/

public section

open scoped Matrix.Norms.Frobenius

namespace Matrix

universe u v

variable {m : Type u} {n : Type v}

variable [Fintype m] [Fintype n]

/-- The real-linear isometry from Frobenius matrices to the Euclidean space of their entries. -/
@[expose] noncomputable def frobeniusEuclidean : Matrix m n ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (m × n) where
  toFun A := WithLp.toLp 2 (fun ij ↦ A ij.1 ij.2)
  invFun entries := Matrix.of (fun row col ↦ entries (row, col))
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' A := by
    rw [EuclideanSpace.norm_eq, Fintype.sum_prod_type]
    change √(∑ i, ∑ j, ‖A i j‖ ^ 2) = ‖A‖
    rw [← frobenius_norm_sq_eq_sum, Real.sqrt_sq (norm_nonneg A)]

/-- The forward isometry reads the entry at a row-column pair. -/
theorem frobeniusEuclidean_apply (A : Matrix m n ℝ) (ij : m × n) :
    (frobeniusEuclidean A) ij = A ij.1 ij.2 := by
  -- The forward map uses the coordinate reading function.
  rfl

/-- The inverse isometry puts each coordinate in the corresponding matrix entry. -/
theorem frobeniusEuclidean_symm_apply (entries : EuclideanSpace ℝ (m × n)) (row : m) (col : n) :
    (frobeniusEuclidean.symm entries) row col = entries (row, col) := by
  -- The inverse map uses the coordinate reassembly function.
  rfl

/-- The squared Frobenius norm of a finite real matrix is the self-inner-product of its
entry vector in Euclidean space. -/
theorem frobenius_norm_sq_eq_entries_inner (M : Matrix m n ℝ) :
    let entries : EuclideanSpace ℝ (m × n) := WithLp.toLp 2 (fun ij ↦ M ij.1 ij.2)
    ‖M‖ ^ 2 = inner ℝ entries entries := by
  change ‖M‖ ^ 2 = inner ℝ (frobeniusEuclidean M) (frobeniusEuclidean M)
  rw [real_inner_self_eq_norm_sq, LinearIsometryEquiv.norm_map]

/-- The midpoint of two distinct real matrices at equal Frobenius distances from `B`
is strictly closer to `B` in the Frobenius norm. -/
theorem frobenius_norm_midpoint_sub_lt
    {A₁ A₂ B : Matrix m n ℝ}
    (hNorm : ‖A₁ - B‖ = ‖A₂ - B‖) (hne : A₁ ≠ A₂) :
    ‖((1 / 2 : ℝ) • A₁ + (1 / 2 : ℝ) • A₂) - B‖ < ‖A₁ - B‖ := by
  let e : Matrix m n ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (m × n) := frobeniusEuclidean
  have hNormVec : ‖e (A₁ - B)‖ = ‖e (A₂ - B)‖ := by
    simpa only [e.norm_map] using hNorm
  have hNeVec : e (A₁ - B) ≠ e (A₂ - B) := by
    intro h
    exact hne (sub_left_inj.mp (e.injective h))
  have hMid :
      ((1 / 2 : ℝ) • A₁ + (1 / 2 : ℝ) • A₂) - B =
        (1 / 2 : ℝ) • ((A₁ - B) + (A₂ - B)) := by
    rw [smul_add, smul_sub, smul_sub, sub_add_sub_comm, ← add_smul,
      show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, one_smul]
  rw [hMid, ← e.norm_map ((1 / 2 : ℝ) • ((A₁ - B) + (A₂ - B))),
    ← e.norm_map (A₁ - B), e.map_smul, e.map_add]
  exact (norm_midpoint_lt_iff hNormVec).2 hNeVec

/-- Read the Frobenius pairing from one Euclidean coordinate vector. -/
theorem inner_frobeniusEuclidean (v : EuclideanSpace ℝ (m × n)) (A : Matrix m n ℝ) :
    inner ℝ v (frobeniusEuclidean A) = ∑ ij : m × n, v ij * A ij.1 ij.2 := by
  simp [PiLp.inner_apply, RCLike.inner_apply, frobeniusEuclidean_apply, mul_comm]

theorem inner_frobeniusEuclidean_eq_trace (A B : Matrix m n ℝ) :
    inner ℝ (frobeniusEuclidean A) (frobeniusEuclidean B) = (Aᵀ * B).trace := by
  rw [inner_frobeniusEuclidean, Fintype.sum_prod_type, trace_transpose_mul_eq_sum_entrywise_mul]
  rfl

theorem inner_frobeniusEuclidean_diagonal [DecidableEq n] (d : n → ℝ) (A : Matrix n n ℝ) :
    inner ℝ (frobeniusEuclidean (diagonal d)) (frobeniusEuclidean A) = ∑ i, d i * A i i := by
  simp [inner_frobeniusEuclidean, Fintype.sum_prod_type, frobeniusEuclidean_apply, diagonal_apply]

theorem inner_frobeniusEuclidean_orthogonal_conj [DecidableEq n] (A B O : Matrix n n ℝ)
    (h : O * Oᵀ = 1) :
    inner ℝ (frobeniusEuclidean A) (frobeniusEuclidean B) =
      inner ℝ (frobeniusEuclidean (Oᵀ * A * O)) (frobeniusEuclidean (Oᵀ * B * O)) := by
  rw [inner_frobeniusEuclidean_eq_trace, inner_frobeniusEuclidean_eq_trace]
  have ht : (Oᵀ)ᵀ * Oᵀ = 1 := by simpa using h
  simpa using (trace_transpose_mul_of_orthogonal ht ht A B).symm

end Matrix
