/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Set.Graph
public import Mathlib.Topology.Constructions

/-!
# Graph closure of a set-valued map

Taking the closure of each fiber of a set-valued map gives a graph contained in
the closure of the original graph, since each fiber embeds continuously at its
fixed base point. If the resulting graph is closed in the product topology, it
equals the closure of the original graph.
-/

@[expose] public section

namespace SetValuedOperator

/-- If a set-valued map has closed graph and each of its fibers is the closure of the
corresponding fiber of another map, its graph is the closure of the other graph. -/
lemma graph_eq_closure_of_fiberClosure
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (A B : X → Set Y)
    (hGraphClosed : _root_.IsClosed (graph B))
    (hFiberClosure : ∀ x, closure (A x) = B x) :
    graph B = closure (graph A) := by
  apply Set.Subset.antisymm
  · intro p hp
    -- Step 1: keep the base point fixed and use the pointwise fiber closure to place the target
    -- graph point inside the closure of the corresponding vertical slice of the raw graph.
    have hpFiber : p.2 ∈ closure (A p.1) := by
      rw [hFiberClosure p.1]
      exact hp
    have hImageMem : p ∈ (fun y : Y => (p.1, y)) '' closure (A p.1) := by
      exact ⟨p.2, hpFiber, rfl⟩
    have hImageClosure :
        (fun y : Y => (p.1, y)) '' closure (A p.1) ⊆
          closure ((fun y : Y => (p.1, y)) '' A p.1) := by
      exact image_closure_subset_closure_image (continuous_const.prodMk continuous_id)
    have hpImage : p ∈ closure ((fun y : Y => (p.1, y)) '' A p.1) :=
      hImageClosure hImageMem
    have hImageSubsetGraph :
        ((fun y : Y => (p.1, y)) '' A p.1) ⊆ graph A := by
      intro q hq
      rcases hq with ⟨y, hy, rfl⟩
      exact hy
    exact closure_mono hImageSubsetGraph hpImage
  · -- Step 2: the raw graph is fiberwise contained in the target graph, so closedness of the
    -- target graph forces it to contain the raw graph closure as well.
    exact closure_minimal
      (by
        intro p hp
        have hpFiber : p.2 ∈ A p.1 := by
          exact hp
        have hpClosure : p.2 ∈ closure (A p.1) := subset_closure hpFiber
        rw [hFiberClosure p.1] at hpClosure
        exact hpClosure)
      hGraphClosed

end SetValuedOperator
