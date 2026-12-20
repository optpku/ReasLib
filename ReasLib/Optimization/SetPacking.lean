/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Order.Pi
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Set.Defs

/-!
# Matrix formulation of set packing

The set `SetPacking.feasibleSet A` consists of the binary integer vectors
satisfying the componentwise inequality `A *ᵥ x ≤ 1`. For an incidence
matrix, this means that each row occurs in at most one selected column.
The membership lemma exposes the binary and matrix constraints.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming* (2014), Section 2.4.
-/

open scoped Matrix

public section

namespace SetPacking

section FeasibleSet

variable {row col : Type} [Fintype col]

/-- The matrix-side set packing feasible region attached to `A` consists of the binary integer
vectors `x` satisfying `A *ᵥ x ≤ 1`. -/
def feasibleSet (A : Matrix row col ℤ) : Set (col → ℤ) :=
  {x | (∀ j, x j = 0 ∨ x j = 1) ∧ A *ᵥ x ≤ (1 : row → ℤ)}

/-- Membership in `SetPacking.feasibleSet A` is exactly the binary condition together with the
packing inequalities `A *ᵥ x ≤ 1`. -/
theorem mem_feasibleSet_iff
    {A : Matrix row col ℤ} {x : col → ℤ} :
    x ∈ feasibleSet A ↔
      (∀ j, x j = 0 ∨ x j = 1) ∧ A *ᵥ x ≤ (1 : row → ℤ) := by
  exact Iff.rfl

end FeasibleSet

end SetPacking
