/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Ring.Action.Pointwise.Set

/-!
# Pointwise negation of sets in modules

For a subset of a module over a ring, taking the negatives of its elements gives
the same set as multiplying each element by the scalar `-1`. The lemma
`Set.neg_eq_neg_one_smul` expresses this equality for the pointwise set operations.
-/

open scoped Pointwise

/-- Pointwise negation of a set in a module is scalar multiplication by `-1`. -/
public theorem Set.neg_eq_neg_one_smul {R E : Type*} [Ring R] [AddCommGroup E] [Module R E]
    (C : Set E) : -C = (-1 : R) • C := by
  simpa only [one_smul] using (Set.neg_smul_set (1 : R) C).symm
