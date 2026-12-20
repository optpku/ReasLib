/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Diagonal majorants from absolute row sums

For a real symmetric matrix `L`, let `D` be diagonal with entries given by the sums
of the absolute values in the rows of `L`. The matrix `D - L` is positive semidefinite.
Equivalently, `D` bounds the quadratic form of `L` from above.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 10.6.
-/

open scoped BigOperators Matrix

public section

namespace Matrix

variable {n : ℕ}

/-- Subtracting a symmetric matrix from the diagonal matrix of its row
absolute sums produces a positive-semidefinite matrix. -/
lemma posSemidef_diagonal_rowAbsSum_sub
    (L : Matrix (Fin n) (Fin n) ℝ) (hL : L.IsSymm) :
    (Matrix.diagonal (fun i ↦ ∑ j, |L i j|) - L).PosSemidef := by
  let rowAbs : Fin n → ℝ := fun i ↦ ∑ j, |L i j|
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · -- Over `ℝ`, symmetry is the same as Hermitian symmetry.
    exact Matrix.isHermitian_iff_isSymm.mpr ((Matrix.isSymm_diagonal rowAbs).sub hL)
  · intro x
    let quadratic : ℝ := ∑ i, ∑ j, x i * L i j * x j
    let bound : ℝ := ∑ i, rowAbs i * x i ^ 2
    have hpair :
        ∀ i j, 2 * |x i * L i j * x j| ≤ |L i j| * x i ^ 2 + |L i j| * x j ^ 2 := by
      intro i j
      have hab : 2 * |x i| * |x j| ≤ |x i| ^ 2 + |x j| ^ 2 := by
        simpa [sq, mul_assoc] using two_mul_le_add_sq (|x i|) (|x j|)
      have hmul :
          |L i j| * (2 * |x i| * |x j|) ≤ |L i j| * (|x i| ^ 2 + |x j| ^ 2) :=
        mul_le_mul_of_nonneg_left hab (abs_nonneg _)
      calc
        2 * |x i * L i j * x j|
            = |L i j| * (2 * |x i| * |x j|) := by
                rw [abs_mul, abs_mul]
                ring
        _ ≤ |L i j| * (|x i| ^ 2 + |x j| ^ 2) := hmul
        _ = |L i j| * x i ^ 2 + |L i j| * x j ^ 2 := by
              rw [mul_add, sq_abs, sq_abs]
    have hleft :
        ∑ i, ∑ j, 2 * |x i * L i j * x j| = 2 * ∑ i, ∑ j, |x i * L i j * x j| := by
      simp [two_mul, Finset.mul_sum]
    have hrow :
        ∑ i, ∑ j, |L i j| * x i ^ 2 = bound := by
      unfold bound rowAbs
      refine Finset.sum_congr rfl ?_
      intro i hi
      rw [← Finset.sum_mul]
    have hcol :
        ∑ i, ∑ j, |L i j| * x j ^ 2 = bound := by
      unfold bound rowAbs
      calc
        ∑ i, ∑ j, |L i j| * x j ^ 2
            = ∑ j, ∑ i, |L i j| * x j ^ 2 := by
                rw [Finset.sum_comm]
        _ = ∑ j, (∑ i, |L i j|) * x j ^ 2 := by
              refine Finset.sum_congr rfl ?_
              intro j hj
              rw [← Finset.sum_mul]
        _ = ∑ j, (∑ i, |L j i|) * x j ^ 2 := by
              refine Finset.sum_congr rfl ?_
              intro j hj
              congr 1
              refine Finset.sum_congr rfl ?_
              intro i hi
              exact congrArg abs (hL.apply j i)
        _ = bound := by
              rfl
    have habs_bound : |quadratic| ≤ bound := by
      have habs_sum :
          |quadratic| ≤ ∑ i, ∑ j, |x i * L i j * x j| := by
        unfold quadratic
        calc
          |∑ i, ∑ j, x i * L i j * x j| ≤ ∑ i, |∑ j, x i * L i j * x j| :=
            Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i, ∑ j, |x i * L i j * x j| := by
              exact Finset.sum_le_sum fun i hi => Finset.abs_sum_le_sum_abs _ _
      have hpair_sum :
          2 * ∑ i, ∑ j, |x i * L i j * x j| ≤ 2 * bound := by
        have hpair_sum' :
            ∑ i, ∑ j, 2 * |x i * L i j * x j| ≤
              ∑ i, ∑ j, (|L i j| * x i ^ 2 + |L i j| * x j ^ 2) := by
          exact Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => hpair i j
        have hright :
            ∑ i, ∑ j, (|L i j| * x i ^ 2 + |L i j| * x j ^ 2) = 2 * bound := by
          calc
            ∑ i, ∑ j, (|L i j| * x i ^ 2 + |L i j| * x j ^ 2)
                = (∑ i, ∑ j, |L i j| * x i ^ 2) + (∑ i, ∑ j, |L i j| * x j ^ 2) := by
                    simp [Finset.sum_add_distrib]
            _ = bound + bound := by
                  rw [hrow, hcol]
            _ = 2 * bound := by
                  ring
        rw [hleft, hright] at hpair_sum'
        exact hpair_sum'
      have habs_terms : ∑ i, ∑ j, |x i * L i j * x j| ≤ bound := by
        linarith
      exact habs_sum.trans habs_terms
    have hquadratic_le : quadratic ≤ bound := by
      exact le_trans (le_abs_self quadratic) habs_bound
    have hdiag :
        star x ⬝ᵥ (Matrix.diagonal rowAbs *ᵥ x) = bound := by
      unfold bound rowAbs
      calc
        star x ⬝ᵥ (Matrix.diagonal (fun i ↦ ∑ j, |L i j|) *ᵥ x)
            = ∑ i, x i * ((∑ j, |L i j|) * x i) := by
                simp [dotProduct, Matrix.mulVec_diagonal]
        _ = ∑ i, (∑ j, |L i j|) * x i ^ 2 := by
              refine Finset.sum_congr rfl ?_
              intro i hi
              ring
    have hoff :
        star x ⬝ᵥ (L *ᵥ x) = quadratic := by
      unfold quadratic
      simp [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
    have hquad :
        star x ⬝ᵥ ((Matrix.diagonal rowAbs - L) *ᵥ x) = bound - quadratic := by
      rw [Matrix.sub_mulVec, dotProduct_sub, hdiag, hoff]
    rw [hquad]
    linarith

end Matrix
