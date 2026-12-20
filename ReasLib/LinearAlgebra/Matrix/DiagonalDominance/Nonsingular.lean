/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import ReasLib.LinearAlgebra.Matrix.DiagonalDominance.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Nonsingularity of diagonally dominant matrices

A finite real matrix with strict row diagonal dominance is invertible by the
Gershgorin determinant criterion. Weak row diagonal dominance also suffices
when the matrix is irreducible and at least one row satisfies the strict inequality.

For the latter result, the coordinates where a nonzero kernel vector attains
its maximum absolute value would form a nonempty proper subset. The matrix
entries from those rows to columns outside the subset would all vanish,
contradicting irreducibility.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear
  Programming*, Chapter 1.
-/

open scoped BigOperators Matrix

namespace Matrix

variable {ι : Type*} [Fintype ι]

/-- The maximum absolute value of a coordinate of a vector on a nonempty finite index type. -/
private noncomputable def maxAbs [hι : Nonempty ι] (v : ι → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i => |v i|

/-- The finset of all indices where a vector attains its maximum absolute value. -/
private noncomputable def maxAbsIndexSet [hι : Nonempty ι] (v : ι → ℝ) : Finset ι :=
  @Finset.filter ι (fun i => |v i| = maxAbs v)
    (fun _ => Classical.propDecidable _) Finset.univ

/-- Some coordinate of a vector on a nonempty finite index type attains the maximum absolute value. -/
private theorem maxAbsIndexSet_nonempty [hι : Nonempty ι] (v : ι → ℝ) :
    (maxAbsIndexSet v).Nonempty := by
  -- Choose an index where the finite set of absolute values attains its supremum.
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty fun j => |v j|
  refine ⟨i, ?_⟩
  simp [maxAbsIndexSet, maxAbs, hi]

/-- The absolute value of every coordinate is bounded by the maximum absolute value. -/
private theorem abs_le_maxAbs [hι : Nonempty ι] (v : ι → ℝ) (i : ι) :
    |v i| ≤ maxAbs v := by
  -- This is the defining upper-bound property of the finite supremum.
  simpa only [maxAbs] using Finset.le_sup' (f := fun j => |v j|) (Finset.mem_univ i)

/-- A nonzero vector has a positive maximum absolute value. -/
private theorem maxAbs_pos_of_ne_zero [hι : Nonempty ι] {v : ι → ℝ} (hv : v ≠ 0) :
    0 < maxAbs v := by
  -- A nonzero coordinate gives a positive lower bound on the maximal absolute value.
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra h
    apply hv
    ext i
    have hi' : ¬ v i ≠ 0 := by
      exact fun hvi => h ⟨i, hvi⟩
    simpa using hi'
  exact lt_of_lt_of_le (abs_pos.mpr hi) (abs_le_maxAbs v i)

variable [DecidableEq ι]

/-- A strictly row diagonally dominant real matrix has nonzero determinant by the Gershgorin
determinant criterion. -/
private theorem det_ne_zero_of_isStrictlyDiagonallyDominant
    (A : Matrix ι ι ℝ) (hA : A.IsStrictlyDiagonallyDominant) :
    A.det ≠ 0 := by
  -- The strict row inequalities are exactly the hypotheses of mathlib's Gershgorin lemma.
  apply det_ne_zero_of_sum_row_lt_diag (A := A)
  simpa only [Real.norm_eq_abs] using isStrictlyDiagonallyDominant_iff.mp hA

/-- At an index of maximal absolute value of a kernel vector, the diagonal term is bounded by
the sum of absolute values of the off-diagonal terms in that row. -/
private theorem row_kernel_bound_of_mem_maxAbsIndexSet [hι : Nonempty ι]
    (A : Matrix ι ι ℝ) (v : ι → ℝ) (hAv : A *ᵥ v = 0)
    {k : ι} (hk : k ∈ maxAbsIndexSet v) :
    |A k k| * maxAbs v ≤ ∑ j ∈ Finset.univ.erase k, |A k j| * |v j| := by
  -- Evaluate the kernel equation in row `k` and isolate the diagonal summand.
  have hrow : ∑ j, A k j * v j = 0 := by
    simpa [Matrix.mulVec, dotProduct] using congrFun hAv k
  have hsplit : A k k * v k + ∑ j ∈ Finset.univ.erase k, A k j * v j = 0 := by
    exact (Finset.add_sum_erase _ (fun j => A k j * v j) (Finset.mem_univ k)).trans hrow
  have hdiag : A k k * v k = -∑ j ∈ Finset.univ.erase k, A k j * v j :=
    (add_eq_zero_iff_eq_neg).mp hsplit
  have hkabs : |v k| = maxAbs v := by
    simpa [maxAbsIndexSet] using hk
  -- Taking absolute values and the triangle inequality gives the desired bound.
  calc
    |A k k| * maxAbs v = |A k k * v k| := by rw [abs_mul, hkabs]
    _ = |∑ j ∈ Finset.univ.erase k, A k j * v j| := by rw [hdiag, abs_neg]
    _ ≤ ∑ j ∈ Finset.univ.erase k, |A k j * v j| := by
      simpa using
        (Finset.abs_sum_le_sum_abs (fun j => A k j * v j) (Finset.univ.erase k))
    _ = ∑ j ∈ Finset.univ.erase k, |A k j| * |v j| := by
      simp [abs_mul]

/-- In a diagonally dominant real matrix, a row of maximal absolute value for a nonzero kernel
vector has zero entries in the columns outside the maximizing finset. -/
private theorem zero_entry_of_mem_maxAbsIndexSet [hι : Nonempty ι]
    (A : Matrix ι ι ℝ) (v : ι → ℝ) (hDiag : A.IsDiagonallyDominant)
    (hv0 : v ≠ 0) (hAv : A *ᵥ v = 0) {k j : ι} (hk : k ∈ maxAbsIndexSet v)
    (hj : j ∉ maxAbsIndexSet v) :
    A k j = 0 := by
  by_contra hkj
  have hmax_pos : 0 < maxAbs v := maxAbs_pos_of_ne_zero hv0
  have hrow :=
    row_kernel_bound_of_mem_maxAbsIndexSet A v hAv hk
  have hjk : j ≠ k := by
    intro hEq
    apply hj
    simpa [hEq] using hk
  have hj_lt : |v j| < maxAbs v := by
    refine lt_of_le_of_ne (abs_le_maxAbs v j) ?_
    simpa [maxAbsIndexSet] using hj
  have hsum_lt :
      ∑ l ∈ Finset.univ.erase k, |A k l| * |v l| <
        ∑ l ∈ Finset.univ.erase k, |A k l| * maxAbs v := by
    -- The `j`-summand is strictly smaller while every other summand is bounded by `maxAbs v`.
    refine Finset.sum_lt_sum ?_ ?_
    · intro l _
      exact mul_le_mul_of_nonneg_left (abs_le_maxAbs v l) (abs_nonneg _)
    · refine ⟨j, by simp [hjk], ?_⟩
      exact mul_lt_mul_of_pos_left hj_lt (abs_pos.mpr hkj)
  have hdiag_mul :
      ∑ l ∈ Finset.univ.erase k, |A k l| * maxAbs v ≤ |A k k| * maxAbs v := by
    -- Multiply the diagonal-dominance inequality by the positive maximal modulus.
    calc
      ∑ l ∈ Finset.univ.erase k, |A k l| * maxAbs v =
          (∑ l ∈ Finset.univ.erase k, |A k l|) * maxAbs v := by
            rw [Finset.sum_mul]
      _ ≤ |A k k| * maxAbs v :=
        mul_le_mul_of_nonneg_right (hDiag k) (le_of_lt hmax_pos)
  -- The row bound and diagonal dominance now contradict the strict summand gap.
  exact (lt_irrefl (|A k k| * maxAbs v))
    (lt_of_le_of_lt hrow (lt_of_lt_of_le hsum_lt hdiag_mul))

/-- A strictly diagonally dominant row cannot be an index of maximal absolute value for a
nonzero kernel vector. -/
private theorem strict_row_not_mem_maxAbsIndexSet [hι : Nonempty ι]
    (A : Matrix ι ι ℝ) (v : ι → ℝ) (hv0 : v ≠ 0) (hAv : A *ᵥ v = 0)
    {i : ι} (hstrict : ∑ j ∈ Finset.univ.erase i, |A i j| < |A i i|) :
    i ∉ maxAbsIndexSet v := by
  intro hi
  have hmax_pos : 0 < maxAbs v := maxAbs_pos_of_ne_zero hv0
  have hrow :=
    row_kernel_bound_of_mem_maxAbsIndexSet A v hAv hi
  have hsum_le :
      ∑ j ∈ Finset.univ.erase i, |A i j| * |v j| ≤
        ∑ j ∈ Finset.univ.erase i, |A i j| * maxAbs v := by
    -- Replace each `|v j|` by the common upper bound `maxAbs v`.
    refine Finset.sum_le_sum ?_
    intro j _
    exact mul_le_mul_of_nonneg_left (abs_le_maxAbs v j) (abs_nonneg _)
  have hstrict_mul :
      ∑ j ∈ Finset.univ.erase i, |A i j| * maxAbs v < |A i i| * maxAbs v := by
    -- The strict row inequality survives multiplication by the positive maximal modulus.
    calc
      ∑ j ∈ Finset.univ.erase i, |A i j| * maxAbs v =
          (∑ j ∈ Finset.univ.erase i, |A i j|) * maxAbs v := by
            rw [Finset.sum_mul]
      _ < |A i i| * maxAbs v := mul_lt_mul_of_pos_right hstrict hmax_pos
  -- Chaining the three inequalities produces the impossible strict self-inequality.
  exact (lt_irrefl (|A i i| * maxAbs v))
    (lt_of_le_of_lt hrow (lt_of_le_of_lt hsum_le hstrict_mul))

/-- A singular diagonally dominant real matrix with a strict row is subset reducible. The
maximal-absolute-value coordinates of a nonzero kernel vector give a nonempty proper finset
whose rows vanish in every outside column. -/
public theorem isSubsetReducible_of_singular_diagonallyDominant
    (A : Matrix ι ι ℝ) (hDiag : A.IsDiagonallyDominant)
    (hStrict : ∃ i : ι, ∑ j ∈ Finset.univ.erase i, |A i j| < |A i i|) (hdet : A.det = 0) :
    A.IsSubsetReducible := by
  obtain ⟨i0, hi0_strict⟩ := hStrict
  have hι : Nonempty ι := ⟨i0⟩
  obtain ⟨v, hv0, hAv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  let J : Finset ι := maxAbsIndexSet (hι := hι) v
  have hJ_nonempty : J.Nonempty := by
    -- A finite maximum is attained, so the candidate subset is nonempty.
    exact maxAbsIndexSet_nonempty (hι := hι) v
  have hi0_not_mem : i0 ∉ J := by
    -- The strict row witness proves that `J` is a proper subset.
    exact strict_row_not_mem_maxAbsIndexSet (hι := hι) A v hv0 hAv hi0_strict
  have hJ_ssubset : J ⊂ Finset.univ := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ J, ?_⟩
    intro hEq
    exact hi0_not_mem (hEq ▸ Finset.mem_univ i0)
  have hJ_card : J.card < Fintype.card ι := by
    -- Proper containment in `Finset.univ` gives the needed cardinal bound.
    simpa only [Finset.card_univ] using Finset.card_lt_card hJ_ssubset
  refine ⟨J, hJ_nonempty, hJ_card, ?_⟩
  intro k j hk hj
  -- Closure of `J` under outgoing nonzero edges is the core maximal-modulus lemma.
  exact zero_entry_of_mem_maxAbsIndexSet (hι := hι) A v hDiag hv0 hAv hk hj

/-- A strictly or irreducibly row diagonally dominant real square matrix is invertible.
Irreducible diagonal dominance uses subset irreducibility and a strict inequality in at least
one row of a diagonally dominant matrix. -/
public theorem isUnit_of_strict_or_irreduciblyDiagonallyDominant
    (A : Matrix ι ι ℝ)
    (hA : A.IsStrictlyDiagonallyDominant ∨ A.IsIrreduciblyDiagonallyDominant) :
    IsUnit A := by
  rw [Matrix.isUnit_iff_isUnit_det]
  rcases hA with hA | hA
  · -- The strict branch closes immediately once the determinant is known to be nonzero.
    exact isUnit_iff_ne_zero.mpr (det_ne_zero_of_isStrictlyDiagonallyDominant A hA)
  · refine isUnit_iff_ne_zero.mpr ?_
    intro hdet
    exact hA.isIrreducible
      (isSubsetReducible_of_singular_diagonallyDominant
        A hA.isDiagonallyDominant hA.exists_strict_row hdet)

end Matrix
