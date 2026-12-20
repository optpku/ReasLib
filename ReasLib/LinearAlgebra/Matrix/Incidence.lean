/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Data.Int.Cast.Lemmas

/-!
# Incidence matrices of finite-set families

A row of an incidence matrix is the indicator of its corresponding finite
set. Multiplying by a vector therefore returns the sum of its coordinates
over each row's set. The module also constructs the integer incidence matrix
whose rows are indexed by a finite family of supports and proves the same
subset-sum formula after casting its entries to a ring.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer
  Programming*, Sections 2.4 and 4.12.
-/

open scoped BigOperators Matrix

public section

namespace Matrix

section IncidenceMatrix

variable {row col : Type} {R : Type*} [DecidableEq col] [Semiring R]

/-- The incidence matrix of a finite-set family, with entries one on membership and zero otherwise. -/
@[expose] def incidenceMatrix (family : row → Finset col) : Matrix row col R :=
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

/-- The integer incidence matrix with one row for each member of the finite support family `S`. -/
@[expose] def ofRowSupports {n : Type} [DecidableEq n]
    (S : Finset (Finset n)) : Matrix S n ℤ :=
  incidenceMatrix (fun s : S ↦ (s : Finset n))

/-- The entry in row `s` and column `j` is the integer indicator of membership in `s`. -/
theorem ofRowSupports_apply {n : Type} [DecidableEq n]
    (S : Finset (Finset n)) (s : S) (j : n) :
    ofRowSupports S s j = if j ∈ (s : Finset n) then 1 else 0 :=
  rfl

/-- Multiplying an integer support matrix cast to a ring by a vector evaluates the subset sum
indexed by each row. -/
theorem ofRowSupports_mulVec_apply {n : Type} [Fintype n] [DecidableEq n]
    {R : Type*} [Ring R] (S : Finset (Finset n)) (x : n → R) (s : S) :
    (((ofRowSupports S).map (Int.castRingHom R)) *ᵥ x) s = (s : Finset n).sum x := by
  have hmap : (ofRowSupports S).map (Int.castRingHom R) =
      (incidenceMatrix (fun t : S ↦ (t : Finset n)) : Matrix S n R) := by
    ext t j
    by_cases h : j ∈ (t : Finset n) <;>
      simp [map_apply, ofRowSupports_apply, incidenceMatrix, h]
  rw [hmap]
  exact incidenceMatrix_mulVec_apply (fun t : S ↦ (t : Finset n)) x s

end Matrix
