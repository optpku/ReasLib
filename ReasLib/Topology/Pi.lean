module

public import Mathlib.Topology.Constructions

public section

open scoped Topology

namespace Pi

universe u v

/-- The canonical topology on a dependent product is coarsest among the topologies
for which every coordinate projection is continuous. -/
theorem le_topologicalSpace_of_continuous_apply
    {I : Type u} {Ω : I → Type v} [∀ i, TopologicalSpace (Ω i)]
    {τ : TopologicalSpace (∀ i, Ω i)}
    (hτ : ∀ i, Continuous[τ, inferInstance] (fun x : ∀ i, Ω i ↦ x i)) :
    τ ≤ Pi.topologicalSpace := by
  have h : Continuous[τ, Pi.topologicalSpace] id := continuous_pi_iff.mpr hτ
  exact continuous_id_iff_le.mp h

end Pi
