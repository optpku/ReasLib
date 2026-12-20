/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Separation.Hausdorff

/-!
# Convergence to a unique cluster point

A net taking values in a compact subset of a Hausdorff space converges to
its unique cluster point. Compactness supplies a cluster point for any subnet
that stays outside a neighborhood of the proposed limit, so uniqueness
forces eventual membership in every neighborhood of that limit.

## References

* Heinz H. Bauschke and Patrick L. Combettes,
  *Convex Analysis and Monotone Operator Theory in Hilbert Spaces*, 2nd ed., Chapter 1.
-/

open Filter

universe u v

@[expose] public section

/-- A net in a compact subset of a Hausdorff space converges to its unique cluster point. -/
theorem tendsto_of_unique_cluster_point_on_compact {X : Type u} [TopologicalSpace X] [T2Space X]
    {A : Type v} [Preorder A] [IsDirectedOrder A] {C : Set X} (hC : IsCompact C) {ξ : A → X}
    (hξC : ∀ a, ξ a ∈ C) {x : X} (_hx : MapClusterPt x atTop ξ)
    (hunique : ∀ y : X, MapClusterPt y atTop ξ → y = x) :
    Tendsto ξ atTop (nhds x) := by
  exact hC.tendsto_nhds_of_unique_mapClusterPt (Filter.Eventually.of_forall hξC) fun y _ hy ↦
    hunique y hy

end
