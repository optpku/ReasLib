/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# Upper triangular two-by-two invertible matrices

Over a commutative ring, the invertible two-by-two matrices whose entries
below the diagonal vanish form a subgroup. The construction uses
`Matrix.BlockTriangular` to establish closure under multiplication and
inversion. Subgroup membership is equivalent to the lower-left entry
being zero.

## References

* Roger C. Lyndon and Paul E. Schupp, *Combinatorial Group Theory*, Chapter
  III, for the subgroup used in Nagao's theorem.
-/

public section

open scoped MatrixGroups

namespace Matrix.GeneralLinearGroup

variable {R : Type u} [CommRing R]

/-- The subgroup `T(R)` of invertible upper triangular `2 × 2` matrices over `R`. -/
@[expose] def upperTriangular : Subgroup (GL (Fin 2) R) where
  carrier := {g : GL (Fin 2) R | (g : Matrix (Fin 2) (Fin 2) R).BlockTriangular id}
  one_mem' := by
    simpa using
      (Matrix.blockTriangular_one : Matrix.BlockTriangular (1 : Matrix (Fin 2) (Fin 2) R) id)
  mul_mem' := by
    intro a b ha hb
    simpa using Matrix.BlockTriangular.mul ha hb
  inv_mem' := by
    intro g hg
    change ((↑g⁻¹ : Matrix (Fin 2) (Fin 2) R)).BlockTriangular id
    rw [coe_inv]
    exact @Matrix.blockTriangular_inv_of_blockTriangular _ _ _ _ _ _ _ _
      inferInstance g.invertible hg

/-- For `2 × 2` matrices, upper triangularity is equivalent to vanishing lower-left entry. -/
@[simp] theorem mem_upperTriangular_iff {g : GL (Fin 2) R} :
    g ∈ upperTriangular ↔ g 1 0 = 0 := by
  constructor
  · intro hg
    exact hg (show (0 : Fin 2) < 1 by decide)
  · intro hg i j hij
    have hi : i = 1 := by
      apply Fin.ext
      have hi_lt : (i : ℕ) < 2 := i.2
      have hj_lt : (j : ℕ) < 2 := j.2
      have hji : (j : ℕ) < i := by
        simpa using hij
      omega
    subst hi
    have hj : j = 0 := by
      apply Fin.ext
      have hji : (j : ℕ) < 1 := by
        simpa using hij
      omega
    subst hj
    simpa using hg


end Matrix.GeneralLinearGroup
