module

public import Mathlib.Algebra.Order.Pi
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Set.Defs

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
