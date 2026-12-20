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
# Set partitioning

A binary vector selects columns of an integer matrix. Its matrix-vector
product must be the all-ones vector. For an incidence matrix, the equalities
say that each row belongs to exactly one selected set.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*,
  Section 2.4.
-/

open scoped Matrix

public section

namespace SetPartitioning

section FeasibleSet

variable {row col : Type} [Fintype col]

/-- The matrix-side set partitioning feasible region attached to `A` consists of the binary
vectors `x` satisfying `A *ᵥ x = 1`. -/
def feasibleSet (A : Matrix row col ℤ) : Set (col → ℤ) :=
  {x | (∀ j, x j = 0 ∨ x j = 1) ∧ A *ᵥ x = (1 : row → ℤ)}

/-- Membership in `SetPartitioning.feasibleSet A` is exactly the binary condition together with
the partitioning equalities `A *ᵥ x = 1`. -/
theorem mem_feasibleSet_iff
    {A : Matrix row col ℤ} {x : col → ℤ} :
    x ∈ feasibleSet A ↔
      (∀ j, x j = 0 ∨ x j = 1) ∧ A *ᵥ x = (1 : row → ℤ) := by
  exact Iff.rfl

end FeasibleSet

end SetPartitioning
