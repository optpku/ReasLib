module

public import ReasLib.Analysis.AffineSpace.Hyperplane
public import ReasLib.LinearAlgebra.Matrix.DirectedIncidence
public import Mathlib.LinearAlgebra.Matrix.ToLin

@[expose] public section

/-- A directed graph with indexed edges, allowing parallel edges and loops. -/
structure FiniteDirectedGraph (n : ℕ) where
  vertexCount : ℕ
  tail : Fin n → Fin vertexCount
  head : Fin n → Fin vertexCount

namespace FiniteDirectedGraph

variable {n : ℕ}

/-- The head indicator minus the tail indicator for an edge at a vertex. -/
def incidenceCoeff (G : FiniteDirectedGraph n) (v : Fin G.vertexCount) (e : Fin n) : ℝ :=
  (if G.head e = v then 1 else 0) - (if G.tail e = v then 1 else 0)

/-- The linear map taking an edge flow to its signed divergence at each vertex. -/
noncomputable def incidenceMap (G : FiniteDirectedGraph n) :
    (Fin n → ℝ) →ₗ[ℝ] (Fin G.vertexCount → ℝ) :=
  (digraph_incidence_matrix ℝ G.tail G.head).mulVecLin

/-- Divergence at a vertex is the sum of edge flows weighted by signed incidence. -/
theorem incidenceMap_apply (G : FiniteDirectedGraph n) (x : Fin n → ℝ)
    (v : Fin G.vertexCount) :
    G.incidenceMap x v = ∑ e, G.incidenceCoeff v e * x e := by
  simp only [incidenceMap, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
  apply Finset.sum_congr rfl
  intro e _
  congr 1
  by_cases hh : G.head e = v
  · by_cases ht : G.tail e = v
    · have hz (w : Fin G.vertexCount) (hw : w ≠ v) :
          digraph_incidence_matrix ℝ G.tail G.head w e = 0 :=
        digraph_incidence_matrix_eq_zero_of_ne_endpoints ℝ G.tail G.head
          (by rwa [ht]) (by rwa [hh])
      have hsum := sum_digraph_incidence_matrix_column ℝ G.tail G.head e
      rw [Finset.sum_eq_single v (fun w _ hw ↦ hz w hw) (by simp)] at hsum
      simpa only [incidenceCoeff, hh, ht, if_pos rfl, sub_self] using hsum
    · have hne : G.tail e ≠ G.head e := by rwa [hh]
      simpa only [incidenceCoeff, hh, if_pos rfl, if_neg ht, sub_zero] using
        hh ▸ digraph_incidence_matrix_head ℝ G.tail G.head e hne
  · by_cases ht : G.tail e = v
    · have hne : G.tail e ≠ G.head e := by rw [ht]; exact Ne.symm hh
      simpa only [incidenceCoeff, ht, if_pos rfl, if_neg hh, zero_sub] using
        ht ▸ digraph_incidence_matrix_tail ℝ G.tail G.head e hne
    · simpa only [incidenceCoeff, if_neg hh, if_neg ht, sub_zero] using
        digraph_incidence_matrix_eq_zero_of_ne_endpoints ℝ G.tail G.head
          (Ne.symm ht) (Ne.symm hh)

/-- The edge flows with zero divergence. -/
noncomputable def cycleSpace (G : FiniteDirectedGraph n) : Submodule ℝ (Fin n → ℝ) :=
  LinearMap.ker G.incidenceMap

/-- The edge vectors orthogonal to every flow in the cycle space. -/
def tensionSpace (G : FiniteDirectedGraph n) : Set (Fin n → ℝ) :=
  orthogonalComplement n G.cycleSpace

theorem mem_tensionSpace_iff (G : FiniteDirectedGraph n) (p : Fin n → ℝ) :
    p ∈ G.tensionSpace ↔ ∀ x ∈ G.cycleSpace, dotProduct p x = 0 :=
  Iff.rfl

end FiniteDirectedGraph
