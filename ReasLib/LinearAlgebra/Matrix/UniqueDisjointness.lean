/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.Data.Finset.Card

/-!
# The unique disjointness matrix

The rows and columns of `U^n` are indexed by subsets of `Fin n`.
Its entry at two subsets is zero exactly when they share a single
element. It is one when they are disjoint or share at least two
elements.
-/

public section

/-- The unique disjointness matrix on the subsets of `Fin n` has entry zero when the
row and column subsets intersect in exactly one element and entry one otherwise. -/
@[expose] def unique_disjointness_matrix (n : ℕ) : Matrix (Finset (Fin n)) (Finset (Fin n)) ℕ :=
  Matrix.of fun a b ↦ if (a ∩ b).card = 1 then 0 else 1

namespace UniqueDisjointnessMatrixNotation

scoped notation "U^" n:max => unique_disjointness_matrix n

end UniqueDisjointnessMatrixNotation

open scoped UniqueDisjointnessMatrixNotation

/-- The entry at subsets `a` and `b` is given by testing whether their intersection has
cardinality one. -/
theorem unique_disjointness_matrix_apply {n : ℕ} (a b : Finset (Fin n)) :
    (U^n) a b = if (a ∩ b).card = 1 then 0 else 1 := rfl

/-- An entry of the unique disjointness matrix is zero exactly when its two indexing
subsets meet in exactly one element. -/
theorem unique_disjointness_matrix_eq_zero_iff {n : ℕ} {a b : Finset (Fin n)} :
    (U^n) a b = 0 ↔ (a ∩ b).card = 1 := by
  by_cases h : (a ∩ b).card = 1 <;> simp [unique_disjointness_matrix_apply, h]
