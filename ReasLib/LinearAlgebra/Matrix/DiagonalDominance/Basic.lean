/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Group.Abs
public import ReasLib.LinearAlgebra.Matrix.Reducibility

/-!
# Diagonal dominance

A square matrix is diagonally dominant when the sum of the absolute values of the
off-diagonal entries in each row is bounded by the absolute value of the diagonal
entry. Strict diagonal dominance requires a strict inequality in every row.
Irreducible diagonal dominance combines the weak row bounds with subset
irreducibility and requires a strict bound in at least one row.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006).
-/

@[expose] public section

open scoped BigOperators

namespace Matrix

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup R] [LinearOrder R]

/-- A square matrix is diagonally dominant if, in every row, the sum of the absolute values
of the off-diagonal entries is at most the absolute value of the diagonal entry. -/
def IsDiagonallyDominant (A : Matrix ι ι R) : Prop :=
  ∀ i : ι, ∑ j ∈ Finset.univ.erase i, |A i j| ≤ |A i i|

/-- Diagonal dominance is equivalent to the weak absolute-value bound in every row. -/
@[simp] theorem isDiagonallyDominant_iff {A : Matrix ι ι R} :
    A.IsDiagonallyDominant ↔ ∀ i : ι, ∑ j ∈ Finset.univ.erase i, |A i j| ≤ |A i i| :=
  Iff.rfl

/-- A square matrix is strictly diagonally dominant if, in every row, the sum of the absolute
values of the off-diagonal entries is less than the absolute value of the diagonal entry. -/
def IsStrictlyDiagonallyDominant (A : Matrix ι ι R) : Prop :=
  ∀ i : ι, ∑ j ∈ Finset.univ.erase i, |A i j| < |A i i|

/-- Strict diagonal dominance is equivalent to the strict absolute-value bound in every row. -/
@[simp] theorem isStrictlyDiagonallyDominant_iff {A : Matrix ι ι R} :
    A.IsStrictlyDiagonallyDominant ↔ ∀ i : ι, ∑ j ∈ Finset.univ.erase i, |A i j| < |A i i| :=
  Iff.rfl

/-- A square matrix is irreducibly diagonally dominant if it is diagonally dominant,
subset irreducible, and satisfies the strict diagonal-dominance inequality in at least one row. -/
structure IsIrreduciblyDiagonallyDominant (A : Matrix ι ι R) : Prop where
  /-- The weak diagonal-dominance inequality holds in every row. -/
  isDiagonallyDominant : A.IsDiagonallyDominant
  /-- There is no nonempty proper subset of indices whose rows vanish in all outside columns. -/
  isIrreducible : A.IsSubsetIrreducible
  /-- At least one row satisfies the strict diagonal-dominance inequality. -/
  exists_strict_row : ∃ i : ι, ∑ j ∈ Finset.univ.erase i, |A i j| < |A i i|

/-- A subset-irreducible, strictly diagonally dominant matrix with a nonempty index type
is irreducibly diagonally dominant. -/
def IsIrreduciblyDiagonallyDominant.of_strict [Nonempty ι] {A : Matrix ι ι R}
    (hStrict : A.IsStrictlyDiagonallyDominant) (hIrreducible : A.IsSubsetIrreducible) :
    IsIrreduciblyDiagonallyDominant A where
  isDiagonallyDominant := fun i => le_of_lt (hStrict i)
  isIrreducible := hIrreducible
  exists_strict_row := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact ⟨i, hStrict i⟩

/-- Irreducible diagonal dominance is equivalent to diagonal dominance, subset irreducibility,
and the existence of a row satisfying the strict diagonal-dominance inequality. -/
theorem isIrreduciblyDiagonallyDominant_iff (A : Matrix ι ι R) :
    A.IsIrreduciblyDiagonallyDominant ↔
      A.IsDiagonallyDominant ∧ A.IsSubsetIrreducible ∧
        ∃ i : ι, ∑ j ∈ Finset.univ.erase i, |A i j| < |A i i| := by
  constructor
  · intro h
    exact ⟨h.isDiagonallyDominant, h.isIrreducible, h.exists_strict_row⟩
  · rintro ⟨hDominant, hIrreducible, hStrict⟩
    exact ⟨hDominant, hIrreducible, hStrict⟩

end Matrix
