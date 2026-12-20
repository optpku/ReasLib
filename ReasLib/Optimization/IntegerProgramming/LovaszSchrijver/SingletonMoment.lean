/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import ReasLib.Analysis.Convex.Homogenization
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Ring

/-!
# Moment matrices for zero and singleton vectors

The singleton moment matrix has first column equal to the homogenized point
and a diagonal lower block. Its data columns are the homogenized coordinate
unit vectors scaled by the corresponding coordinates. Its quadratic form
expresses the weight on zero as one minus the sum of the coordinate weights.
This proves positive semidefiniteness when the coordinates are nonnegative
and their sum is at most one.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 10.6.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace ReasLib.Optimization.IntegerProgramming

variable {n : ℕ}

/-- The homogenized lift of the singleton indicator at `i` is the sum of the leading
and the `i.succ` standard basis vectors. -/
lemma homogenizedPoint_single_one
    (i : Fin n) :
    homogenized_point (Pi.single i (1 : ℝ)) =
      (Pi.single 0 (1 : ℝ) : Fin (n + 1) → ℝ) + Pi.single i.succ (1 : ℝ) := by
  -- The homogenized indicator has leading coordinate `1` and a single active original entry.
  ext j
  refine Fin.cases ?_ ?_ j
  · simp [homogenized_point]
  · intro k
    by_cases hki : k = i
    · subst hki
      simp [homogenized_point]
    · simp [homogenized_point, hki]

/-- The singleton moment matrix has leading entry `1`, border `x`, and lower block
`diag(x)`. It represents the moments of zero and the singleton vectors with respective
weights `1 - ∑ j, x j` and `x j`. -/
def singletonMomentMatrix
    (x : Fin n → ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  fun a b ↦
    Fin.cases
      (Fin.cases 1 (fun j ↦ x j) b)
      (fun i ↦ Fin.cases (x i) (fun j ↦ if i = j then x i else 0) b)
      a

/-- The leading coordinate of the singleton moment matrix acting on `v` is
`v 0 + ∑ i, x i * v i.succ`. -/
lemma singletonMomentMatrix_mulVec_zero
    (x : Fin n → ℝ)
    (v : Fin (n + 1) → ℝ) :
    (singletonMomentMatrix x).mulVec v 0 = v 0 + ∑ i : Fin n, x i * v i.succ := by
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  simp [singletonMomentMatrix]

/-- The `i.succ` coordinate of the singleton moment matrix acting on `v` is
`x i * (v 0 + v i.succ)`. -/
lemma singletonMomentMatrix_mulVec_succ
    (x : Fin n → ℝ)
    (v : Fin (n + 1) → ℝ)
    (i : Fin n) :
    (singletonMomentMatrix x).mulVec v i.succ = x i * (v 0 + v i.succ) := by
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  have hsum :
      ∑ j : Fin n, singletonMomentMatrix x i.succ j.succ * v j.succ =
        x i * v i.succ := by
    rw [Finset.sum_eq_single i]
    · simp [singletonMomentMatrix]
    · intro j _ hji
      have hij : i ≠ j := fun hij => hji hij.symm
      have hzero : singletonMomentMatrix x i.succ j.succ = 0 := by
        simp [singletonMomentMatrix, hij]
      simp [hzero]
    · intro hi
      exfalso
      exact hi (by simp)
  rw [hsum]
  simp [singletonMomentMatrix]
  ring

/-- The singleton moment quadratic form is the sum of the square of the leading
coordinate weighted by `1 - ∑ j, x j` and the singleton lift squares weighted by `x j`. -/
lemma singletonMomentMatrix_dotProduct_mulVec
    (x : Fin n → ℝ)
    (v : Fin (n + 1) → ℝ) :
    v ⬝ᵥ (singletonMomentMatrix x *ᵥ v) =
      (1 - ∑ j : Fin n, x j) * (v 0)^2 +
        ∑ j : Fin n, x j * (v 0 + v j.succ)^2 := by
  rw [Matrix.dotProduct_mulVec]
  simp [Matrix.vecMul, dotProduct, singletonMomentMatrix]
  rw [Fin.sum_univ_succ]
  simp_rw [Fin.sum_univ_succ]
  simp
  -- Expand the zeroth-coordinate contribution of the quadratic form.
  have hZero :
      (v 0 + ∑ x_1, v x_1.succ * x x_1) * v 0 =
        v 0 ^ 2 + v 0 * ∑ x_1, v x_1.succ * x x_1 := by
    ring
  rw [hZero]
  -- Normalize each nonzero-coordinate contribution to a short polynomial shape.
  have hSucc :
      ∀ i : Fin n,
        (v 0 * x i + v i.succ * x i) * v i.succ =
          v 0 * x i * v i.succ + x i * v i.succ ^ 2 := by
    intro i
    ring
  simp_rw [hSucc]
  rw [Finset.mul_sum]
  -- Merge the two support sums before rewriting the target weighted-squares expression.
  have hCombine :
      (∑ i : Fin n, v 0 * (v i.succ * x i)) +
        ∑ i : Fin n, (v 0 * x i * v i.succ + x i * v i.succ ^ 2) =
      ∑ i : Fin n, (v 0 * (v i.succ * x i) + (v 0 * x i * v i.succ + x i * v i.succ ^ 2)) := by
    symm
    exact Finset.sum_add_distrib
  rw [show v 0 ^ 2 + ∑ i : Fin n, v 0 * (v i.succ * x i) +
          ∑ i : Fin n, (v 0 * x i * v i.succ + x i * v i.succ ^ 2) =
      v 0 ^ 2 + ((∑ i : Fin n, v 0 * (v i.succ * x i)) +
          ∑ i : Fin n, (v 0 * x i * v i.succ + x i * v i.succ ^ 2)) by ac_rfl]
  rw [hCombine]
  have hLeftTerm :
      ∀ i : Fin n,
        v 0 * (v i.succ * x i) + (v 0 * x i * v i.succ + x i * v i.succ ^ 2) =
          2 * v 0 * x i * v i.succ + x i * v i.succ ^ 2 := by
    intro i
    ring
  simp_rw [hLeftTerm]
  rw [sub_eq_add_neg, add_mul, one_mul, neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
  have hRightCombine :
      (∑ i : Fin n, -(x i * v 0 ^ 2)) +
        ∑ i : Fin n, x i * (v 0 + v i.succ) ^ 2 =
      ∑ i : Fin n, (-(x i * v 0 ^ 2) + x i * (v 0 + v i.succ) ^ 2) := by
    symm
    exact Finset.sum_add_distrib
  rw [show v 0 ^ 2 + ∑ i : Fin n, -(x i * v 0 ^ 2) +
          ∑ i : Fin n, x i * (v 0 + v i.succ) ^ 2 =
      v 0 ^ 2 + ((∑ i : Fin n, -(x i * v 0 ^ 2)) +
          ∑ i : Fin n, x i * (v 0 + v i.succ) ^ 2) by ac_rfl]
  rw [hRightCombine]
  have hTerm :
      (fun i : Fin n ↦ 2 * v 0 * x i * v i.succ + x i * v i.succ ^ 2) =
        fun i : Fin n ↦ -(x i * v 0 ^ 2) + x i * (v 0 + v i.succ) ^ 2 := by
    funext i
    ring
  simp [hTerm]

/-- The singleton moment matrix is symmetric. -/
lemma singletonMomentMatrix_transpose
    (x : Fin n → ℝ) :
    (singletonMomentMatrix x)ᵀ =
      singletonMomentMatrix x := by
  -- The explicit witness matrix is symmetric entrywise.
  ext a b
  refine Fin.cases ?_ ?_ a
  · refine Fin.cases ?_ ?_ b
    · simp [singletonMomentMatrix]
    · intro j
      simp [singletonMomentMatrix]
  · intro i
    refine Fin.cases ?_ ?_ b
    · simp [singletonMomentMatrix]
    · intro j
      by_cases hij : i = j
      · subst hij
        simp [singletonMomentMatrix]
      · simp [singletonMomentMatrix, hij, ne_comm.mp hij]

/-- The first column of the singleton moment matrix is the homogenized lift of `x`. -/
lemma singletonMomentMatrix_mulVec_single_zero
    (x : Fin n → ℝ) :
    singletonMomentMatrix x *ᵥ (Pi.single 0 (1 : ℝ) : Fin (n + 1) → ℝ) = homogenized_point x := by
  -- Multiplication by `Pi.single 0 1` extracts the first column.
  rw [Matrix.mulVec_single_one]
  ext j
  refine Fin.cases ?_ ?_ j
  · simp [Matrix.col, singletonMomentMatrix, homogenized_point]
  · intro i
    simp [Matrix.col, singletonMomentMatrix, homogenized_point]

/-- Column `j.succ` of the singleton moment matrix is the homogenized singleton at `j`
scaled by `x j`. -/
lemma singletonMomentMatrix_mulVec_single_succ
    (x : Fin n → ℝ)
    (j : Fin n) :
    singletonMomentMatrix x *ᵥ Pi.single j.succ (1 : ℝ) =
      x j • homogenized_point (Pi.single j (1 : ℝ)) := by
  -- Multiplication by `Pi.single j.succ 1` extracts the `j`th data column.
  rw [Matrix.mulVec_single_one]
  ext i
  refine Fin.cases ?_ ?_ i
  · simp [Matrix.col, singletonMomentMatrix, homogenized_point]
  · intro k
    by_cases hkj : k = j
    · subst hkj
      simp [Matrix.col, singletonMomentMatrix, homogenized_point]
    · simp [Matrix.col, singletonMomentMatrix, homogenized_point, hkj]

/-- The difference of the leading and `i.succ` columns is the homogenized lift of `x`
minus the homogenized singleton at `i` scaled by `x i`. -/
lemma singletonMomentMatrix_mulVec_single_sub
    (x : Fin n → ℝ)
    (i : Fin n) :
    singletonMomentMatrix x *ᵥ (Pi.single 0 1 - Pi.single i.succ 1) =
      homogenized_point x - x i • homogenized_point (Pi.single i (1 : ℝ)) := by
  -- Normalize difference columns through the already computed zero and successor columns.
  rw [Matrix.mulVec_sub, singletonMomentMatrix_mulVec_single_zero,
    singletonMomentMatrix_mulVec_single_succ]

/-- Each data diagonal entry of the singleton moment matrix equals the first-column entry
in the same row. -/
lemma singletonMomentMatrix_diag_eq_firstColumn
    (x : Fin n → ℝ)
    (j : Fin n) :
    singletonMomentMatrix x j.succ j.succ =
      singletonMomentMatrix x j.succ 0 := by
  -- Both entries are the same coordinate weight by definition.
  simp [singletonMomentMatrix]

/-- The singleton moment matrix is positive semidefinite if its weights are nonnegative
and sum to at most one. -/
lemma singletonMomentMatrix_posSemidef
    {x : Fin n → ℝ}
    (hx_nonneg : ∀ j : Fin n, 0 ≤ x j)
    (hx_sum_le_one : ∑ j : Fin n, x j ≤ 1) :
    (singletonMomentMatrix x).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · -- Over `ℝ`, the explicit transpose symmetry is exactly the Hermitian condition.
    simpa [Matrix.IsSymm] using singletonMomentMatrix_transpose x
  · intro v
    -- The quadratic-form normal form turns the PSD check into termwise nonnegativity.
    have hv :
        star v ⬝ᵥ (singletonMomentMatrix x *ᵥ v) =
          (1 - ∑ j : Fin n, x j) * (v 0)^2 +
            ∑ j : Fin n, x j * (v 0 + v j.succ)^2 := by
      simpa using singletonMomentMatrix_dotProduct_mulVec x v
    rw [hv]
    refine add_nonneg ?_ ?_
    · exact mul_nonneg (sub_nonneg.mpr hx_sum_le_one) (sq_nonneg (v 0))
    · refine Finset.sum_nonneg ?_
      intro j hj
      exact mul_nonneg (hx_nonneg j) (sq_nonneg (v 0 + v j.succ))

end ReasLib.Optimization.IntegerProgramming
