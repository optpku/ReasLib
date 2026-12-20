/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
  StacksCore/Topology/Compact/Image.lean
  StacksCore/Topology/Noetherian/ConstructiblePreimage.lean
-/

module

public import Mathlib.Topology.Constructible
public import ReasLib.Topology.Noetherian.Compactness
import ReasLib.Tactic.StacksAttribute

/-! # Retrocompact images and constructible preimages -/

@[expose] public section

add_to_stacks 04Z9 "(1)" isCompact_range

/-- **Stacks 04Z9** (part 2). If `f : X → Y` is continuous and quasi-compact as a map, then its
image `f(X)` is retrocompact in `Y`: it meets every quasi-compact open in a quasi-compact set. -/
@[stacks 04Z9 "part (2)"]
theorem IsSpectralMap.isRetrocompact_range
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf : IsSpectralMap f) :
    IsRetrocompact (Set.range f) := fun _ hUcompact hUopen ↦ by
  rw [Set.inter_comm, ← Set.image_preimage_eq_inter_range]
  exact (hf.isCompact_preimage_of_isOpen hUopen hUcompact).image hf.continuous

/-- **Stacks 053Y.** Let `f : X → Y` be a continuous map from a Noetherian topological space. If
`E ⊆ Y` is constructible in `Y`, then `f ⁻¹' E` is constructible in `X`: preimages preserve opens,
and retrocompactness is automatic in a Noetherian space. -/
@[stacks 053Y]
theorem Topology.IsConstructible.preimage_of_noetherian
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace.NoetherianSpace X]
    {f : X → Y} (hf : Continuous f) {E : Set Y}
    (hE : Topology.IsConstructible E) :
    Topology.IsConstructible (f ⁻¹' E) :=
  hE.preimage hf fun _ _ _ ↦ TopologicalSpace.NoetherianSpace.isRetrocompact _
