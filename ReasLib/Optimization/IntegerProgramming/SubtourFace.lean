/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Combinatorics.SimpleGraph.CutCoordinates
public import ReasLib.Optimization.IntegerProgramming.TravelingSalesmanPolytope

/-! The subtour equality face shared by the two facet arguments. -/

open SimpleGraph CompleteGraphCut

@[expose] public section

noncomputable section

namespace TravelingSalesmanPolytope

/-- The equality face of the traveling salesman polytope cut out by the subtour-elimination
constraint for `S`. -/
def subtourFace (n : ℕ) (S : Finset (Fin n)) :
    Set (complete_graph_edges n → ℝ) :=
  {x | x ∈ travelingSalesmanPolytope n ∧ subtourValue S x = 2}

/-- Membership in `subtourFace n S` means belonging to the traveling salesman
polytope and meeting the subtour-elimination inequality at equality. -/
theorem mem_subtourFace_iff
    {n : ℕ} (S : Finset (Fin n)) (x : complete_graph_edges n → ℝ) :
    x ∈ subtourFace n S ↔
      x ∈ travelingSalesmanPolytope n ∧ subtourValue S x = 2 :=
  Iff.rfl

/-- The equality face is equivalently the equality set of the canonical valid
inequality `(-completeGraphCutIncidenceVector S) ⬝ᵥ x ≤ -2`. -/
theorem mem_subtourFace_iff_neg_cutIncidence
    {n : ℕ} (S : Finset (Fin n)) (x : complete_graph_edges n → ℝ) :
    x ∈ subtourFace n S ↔
      x ∈ travelingSalesmanPolytope n ∧ (-completeGraphCutIncidenceVector S) ⬝ᵥ x = -2 := by
  rw [mem_subtourFace_iff, subtourValue_eq_dotProduct, neg_dotProduct, neg_inj]

/-- A consecutive edge crosses an initial block exactly at its boundary. -/
private lemma cutIncidenceVector_pathEdgeOfIndex_of_initialSegment
    {n : ℕ} (S : Finset (Fin n)) (p : ℕ) (σ : Equiv.Perm (Fin n))
    (hσ : ∀ t : Fin n, σ t ∈ S ↔ (t : ℕ) < p)
    (k : Fin (n - 1)) :
    completeGraphCutIncidenceVector S (path_edge_of_index σ k) =
      if ((k : ℕ) < p) = ((k : ℕ) + 1 < p) then 0 else 1 := by
  -- Rewrite both endpoint memberships using the initial-segment description.
  unfold path_edge_of_index
  rw [completeGraphCutIncidenceVector_apply_pair]
  simp only [hσ]

end TravelingSalesmanPolytope
