module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.Ring.Defs

open scoped BigOperators Matrix

public section

namespace Matrix

section IncidenceMatrix

variable {row col R : Type} [DecidableEq col] [Semiring R]

/-- The incidence matrix of a finite-set family, with entries one on membership and zero otherwise. -/
def incidenceMatrix (family : row → Finset col) : Matrix row col R :=
  fun i j ↦ if j ∈ family i then 1 else 0

/-- An incidence matrix entry is one exactly on membership in the corresponding finite set. -/
theorem incidenceMatrix_apply
    {family : row → Finset col} {i : row} {j : col} :
    incidenceMatrix family i j = if j ∈ family i then 1 else 0 := by
  rfl

/-- Multiplication by an incidence matrix sums a vector over each row's finite-set family. -/
theorem incidenceMatrix_mulVec_apply
    [Fintype col]
    (family : row → Finset col) (x : col → R) (i : row) :
    (incidenceMatrix family *ᵥ x) i = (family i).sum x := by
  simp [mulVec, dotProduct, incidenceMatrix, Finset.sum_ite_mem]

end IncidenceMatrix

end Matrix
