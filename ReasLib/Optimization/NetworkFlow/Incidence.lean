module

public import ReasLib.Optimization.NetworkFlow
public import ReasLib.LinearAlgebra.Matrix.DirectedIncidence
public import Mathlib.Data.Matrix.Mul
import all ReasLib.Optimization.NetworkFlow
import all ReasLib.LinearAlgebra.Matrix.DirectedIncidence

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

end NetworkFlow
