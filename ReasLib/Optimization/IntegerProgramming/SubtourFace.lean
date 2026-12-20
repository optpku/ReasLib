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

end TravelingSalesmanPolytope
