/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.LinearAlgebra.Matrix.Incidence
public import Mathlib.Basic.Real.Basic
import Mathlib.Order.Preorder.Finite

/-!
# Row supports of zero-one matrices

A row of a zero-one matrix acts on a vector by summing its coordinates over the
support of that row. The distinct supports form a finite family ordered by
inclusion. Each row support contains a minimal member of the family and is
contained in a maximal member. The incidence matrices of these two subfamilies
are used in the reduction of covering and packing constraints.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*,
  Section 2.14.
-/

open scoped BigOperators Matrix

public section

namespace Matrix

/-- A `0,1` matrix has only `0` and `1` as entries. -/
@[expose] def IsZeroOne (A : Matrix m n ℤ) : Prop :=
  ∀ i j, A i j = 0 ∨ A i j = 1

/-- A submatrix selected from a zero-one matrix by arbitrary row and column functions is zero-one. -/
lemma IsZeroOne.submatrix {ι κ ι' κ' : Type*} {A : Matrix ι κ ℤ} (hA : IsZeroOne A)
    (row : ι' → ι) (col : κ' → κ) : IsZeroOne (A.submatrix row col) := by
  intro i j
  simpa only [Matrix.submatrix_apply] using hA (row i) (col j)

variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq n]

/-- The support of a row of a matrix, viewed as the set of columns where the entry is nonzero. -/
@[expose] def rowSupport (A : Matrix m n ℤ) (i : m) : Finset n :=
  Finset.univ.filter fun j ↦ A i j ≠ 0

/-- The finite set of distinct row supports of a matrix. -/
@[expose] def rowSupports (A : Matrix m n ℤ) : Finset (Finset n) :=
  Finset.univ.image (rowSupport A)

/-- The inclusion-maximal row supports of a matrix. -/
@[expose] def maximalRowSupports (A : Matrix m n ℤ) : Finset (Finset n) :=
  (rowSupports A).filter fun s ↦
    ∀ t ∈ rowSupports A, s ⊆ t → t ⊆ s

/-- The inclusion-minimal row supports of a matrix. -/
@[expose] def minimalRowSupports (A : Matrix m n ℤ) : Finset (Finset n) :=
  (rowSupports A).filter fun s ↦
    ∀ t ∈ rowSupports A, t ⊆ s → s ⊆ t

/-- The row-deduplicated matrix whose rows are exactly the inclusion-maximal row supports of `A`. -/
@[expose] def maximalSupportMatrix (A : Matrix m n ℤ) : Matrix (maximalRowSupports A) n ℤ :=
  ofRowSupports (maximalRowSupports A)

/-- The row-deduplicated matrix whose rows are exactly the inclusion-minimal row supports of `A`. -/
@[expose] def minimalSupportMatrix (A : Matrix m n ℤ) : Matrix (minimalRowSupports A) n ℤ :=
  ofRowSupports (minimalRowSupports A)

/-- The `i`-th row sum of `A` against an integer vector `x`. -/
@[expose] def integerRowSum (A : Matrix m n ℤ) (i : m) (x : n → ℤ) : ℤ :=
  ∑ j, A i j * x j

/-- The `i`-th row sum of `A` against a real vector `x`. -/
@[expose] def realRowSum (A : Matrix m n ℤ) (i : m) (x : n → ℝ) : ℝ :=
  ∑ j, (A i j : ℝ) * x j

omit [Fintype m] [DecidableEq n] in
/-- After casting to a ring, a row of a zero-one matrix acts by summing over its support. -/
lemma map_mulVec_apply_eq_sum_rowSupport
    {R : Type*} [Ring R] (A : Matrix m n ℤ) (hA : IsZeroOne A)
    (x : n → R) (i : m) :
    (((A.map (Int.castRingHom R)) *ᵥ x) i) = (rowSupport A i).sum x := by
  -- Split each matrix coefficient into its two allowed values.
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, rowSupport, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j hj
  rcases hA i j with hij | hij
  · simp [hij]
  · simp [hij]

/-- Every row support is contained in an inclusion-maximal row support. -/
lemma exists_maximalRowSupport_superset (A : Matrix m n ℤ) (i : m) :
    ∃ s : maximalRowSupports A, rowSupport A i ⊆ (s : Finset n) := by
  -- Extend the chosen support inside the finite poset of all row supports.
  have hi : rowSupport A i ∈ rowSupports A := by
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
  obtain ⟨s, his, hs⟩ := (rowSupports A).exists_le_maximal hi
  refine ⟨⟨s, ?_⟩, his⟩
  exact Finset.mem_filter.mpr ⟨hs.1, hs.2⟩

/-- Every row support contains an inclusion-minimal row support. -/
lemma exists_minimalRowSupport_subset (A : Matrix m n ℤ) (i : m) :
    ∃ s : minimalRowSupports A, (s : Finset n) ⊆ rowSupport A i := by
  -- Shrink the chosen support inside the finite poset of all row supports.
  have hi : rowSupport A i ∈ rowSupports A := by
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
  obtain ⟨s, hsi, hs⟩ := (rowSupports A).exists_le_minimal hi
  refine ⟨⟨s, ?_⟩, hsi⟩
  exact Finset.mem_filter.mpr ⟨hs.1, hs.2⟩

/-- Membership among the distinct row supports is witnessed by an original row. -/
lemma exists_rowSupport_eq_of_mem_rowSupports (A : Matrix m n ℤ) {s : Finset n}
    (hs : s ∈ rowSupports A) : ∃ i, rowSupport A i = s := by
  -- Unpack membership in the image defining the set of row supports.
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hs
  exact ⟨i, hi⟩

omit [Fintype m] [DecidableEq n] in
/-- An integer row sum of a zero-one matrix is the sum over that row's support. -/
lemma integerRowSum_eq_sum_rowSupport (A : Matrix m n ℤ) (hA : IsZeroOne A)
    (i : m) (x : n → ℤ) : integerRowSum A i x = (rowSupport A i).sum x := by
  -- Identify the integer row sum with the mapped matrix-vector product.
  simpa [integerRowSum, Matrix.mulVec, dotProduct] using
    (map_mulVec_apply_eq_sum_rowSupport A hA x i)

omit [Fintype m] [DecidableEq n] in
/-- A real row sum of a zero-one matrix is the sum over that row's support. -/
lemma realRowSum_eq_sum_rowSupport (A : Matrix m n ℤ) (hA : IsZeroOne A)
    (i : m) (x : n → ℝ) : realRowSum A i x = (rowSupport A i).sum x := by
  -- Identify the real row sum with the mapped matrix-vector product.
  simpa [realRowSum, Matrix.mulVec, dotProduct] using
    (map_mulVec_apply_eq_sum_rowSupport A hA x i)

/-- The integer row sum in a support matrix is the subset sum indexed by that row. -/
lemma integerRowSum_ofRowSupports (S : Finset (Finset n)) (s : S) (x : n → ℤ) :
    integerRowSum (ofRowSupports S) s x = (s : Finset n).sum x := by
  -- Specialize the canonical matrix-vector computation to integer coefficients.
  simpa [integerRowSum, Matrix.mulVec, dotProduct] using
    (ofRowSupports_mulVec_apply S x s)

/-- The real row sum in a support matrix is the subset sum indexed by that row. -/
lemma realRowSum_ofRowSupports (S : Finset (Finset n)) (s : S) (x : n → ℝ) :
    realRowSum (ofRowSupports S) s x = (s : Finset n).sum x := by
  -- Specialize the canonical matrix-vector computation to real coefficients.
  simpa [realRowSum, Matrix.mulVec, dotProduct] using
    (ofRowSupports_mulVec_apply S x s)

end Matrix
