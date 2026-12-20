/-
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Ziyu Wang
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Optimization.NetworkFlow
public import ReasLib.LinearAlgebra.Matrix.DirectedIncidence
public import Mathlib.Data.Matrix.Mul
import all ReasLib.Optimization.NetworkFlow
import all ReasLib.LinearAlgebra.Matrix.DirectedIncidence

/-!
# Incidence matrices and flow conservation

Multiplying the directed incidence matrix by an arc vector gives the
incoming sum minus the outgoing sum at each vertex. A loop cancels from
this difference. For real arc vectors, membership in the circulation cone
is therefore equivalent to nonnegativity and a zero matrix product.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*, Section 4.3.
-/

public section

open scoped BigOperators Matrix

namespace NetworkFlow

/-- The directed incidence matrix applied to an arc vector gives the incoming sum minus the
outgoing sum at each vertex, with loops contributing to both sums. -/
theorem digraphIncidence_mulVec_apply
    {V A : Type} {R : Type*} [Fintype A] [Ring R]
    (tail head : A → V) (x : A → R) (v : V) :
    (digraph_incidence_matrix R tail head *ᵥ x) v = incoming head x v - outgoing tail x v := by
  classical
  have hhead : (∑ e, if v = head e then x e else 0) = incoming head x v := by
    rw [incoming_def, incomingArcs, Finset.sum_filter]
    simp only [eq_comm]
  have htail : (∑ e, if v = tail e then x e else 0) = outgoing tail x v := by
    rw [outgoing_def, outgoingArcs, Finset.sum_filter]
    simp only [eq_comm]
  calc
    (digraph_incidence_matrix R tail head *ᵥ x) v =
        ∑ e, ((if v = head e then x e else 0) - (if v = tail e then x e else 0)) := by
      unfold Matrix.mulVec dotProduct
      apply Finset.sum_congr rfl
      intro e _
      simp only [digraph_incidence_matrix, sub_mul, ite_mul, one_mul, zero_mul]
    _ = incoming head x v - outgoing tail x v := by
      rw [Finset.sum_sub_distrib, hhead, htail]


/-- A real arc vector on a digraph with finitely many arcs is a circulation exactly when it is
nonnegative and lies in the kernel of the signed incidence matrix. -/
theorem mem_circulationCone_iff_mulVec_eq_zero
    {V A : Type} [Fintype A] (tail head : A → V) (x : A → ℝ) :
    x ∈ circulationCone tail head ↔
      digraph_incidence_matrix ℝ tail head *ᵥ x = 0 ∧ 0 ≤ x := by
  rw [mem_circulationCone_iff, isCirculation_iff]
  constructor
  · rintro ⟨hflow, hnonneg⟩
    refine ⟨?_, hnonneg⟩
    funext v
    rw [digraphIncidence_mulVec_apply]
    exact sub_eq_zero.mpr (hflow v)
  · rintro ⟨hker, hnonneg⟩
    refine ⟨?_, hnonneg⟩
    intro v
    have hv := congrFun hker v
    rw [digraphIncidence_mulVec_apply] at hv
    exact sub_eq_zero.mp hv

end NetworkFlow
