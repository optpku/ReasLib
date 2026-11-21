module

public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Separation.Hausdorff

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
