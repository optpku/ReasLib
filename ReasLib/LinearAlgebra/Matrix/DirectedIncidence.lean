/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Algebra.Ring.Defs

/-!
# Directed incidence matrices

The directed incidence matrix has a row for each vertex and a column for each arc.
An entry is the indicator of the head minus the indicator of the tail. A non-loop
arc therefore has a `1` at its head and a `-1` at its tail, while a loop gives a
zero column. For a finite vertex type, the entries in every column sum to zero.
-/

open scoped BigOperators Matrix

public section

variable {V A : Type}

/-- The directed incidence matrix with entry equal to the head indicator minus the tail indicator. -/
noncomputable def digraph_incidence_matrix
    (R : Type*) [AddGroup R] [One R] (tail head : A → V) : Matrix V A R :=
  let _ : DecidableEq V := Classical.decEq V
  fun w e ↦ (if w = head e then (1 : R) else 0) - (if w = tail e then 1 else 0)

/-- At the tail of a non-loop arc, the directed incidence-matrix entry is `-1`. -/
theorem digraph_incidence_matrix_tail
    (R : Type*) [AddGroup R] [One R] (tail head : A → V) (e : A)
    (tail_ne_head : tail e ≠ head e) :
    digraph_incidence_matrix R tail head (tail e) e = -1 := by
  classical
  by_cases h : tail e = head e
  · exact (tail_ne_head h).elim
  · simp [digraph_incidence_matrix, h]

/-- At the head of a non-loop arc, the directed incidence-matrix entry is `1`. -/
theorem digraph_incidence_matrix_head
    (R : Type*) [AddGroup R] [One R] (tail head : A → V) (e : A)
    (tail_ne_head : tail e ≠ head e) :
    digraph_incidence_matrix R tail head (head e) e = 1 := by
  classical
  by_cases h : head e = tail e
  · exact (tail_ne_head h.symm).elim
  · simp [digraph_incidence_matrix, h]

/-- Away from both endpoints of an arc, the directed incidence-matrix entry is `0`. -/
lemma digraph_incidence_matrix_eq_zero_of_ne_endpoints
    (R : Type*) [AddGroup R] [One R] (tail head : A → V)
    {w : V} {e : A} (hw_tail : w ≠ tail e) (hw_head : w ≠ head e) :
    digraph_incidence_matrix R tail head w e = 0 := by
  classical
  simp [digraph_incidence_matrix, hw_tail, hw_head]

/-- For a finite vertex type, every directed incidence-matrix column sums to zero. -/
theorem sum_digraph_incidence_matrix_column
    (R : Type*) [AddCommGroup R] [One R] [Fintype V]
    (tail head : A → V) (e : A) :
    ∑ w, digraph_incidence_matrix R tail head w e = 0 := by
  classical
  simp [digraph_incidence_matrix, Finset.sum_sub_distrib]

end
