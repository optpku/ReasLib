module

public import Mathlib.Topology.Covering.Basic
public import Mathlib.Topology.Connected.LocallyPathConnected

@[expose] public section

universe u v

variable {E : Type u} {B : Type v} [TopologicalSpace E] [TopologicalSpace B]

/-- A point of the base has a path-connected evenly covered neighborhood when the map is evenly
covered in the sense of `IsEvenlyCovered`, and the chosen evenly covered neighborhood can be taken
to be path-connected. -/
def IsPathConnectedEvenlyCovered (p : E → B) (b : B) : Prop :=
  DiscreteTopology (p ⁻¹' {b}) ∧
    ∃ V : Set B, b ∈ V ∧ IsOpen V ∧ IsPathConnected V ∧ IsOpen (p ⁻¹' V) ∧
      ∃ H : p ⁻¹' V ≃ₜ V × (p ⁻¹' {b}), ∀ e, (H e).1.1 = p e

namespace IsPathConnectedEvenlyCovered

variable {p : E → B} {b : B}

/-- Forgetting path connectedness turns a path-connected evenly covered neighborhood into an
ordinary evenly covered neighborhood. -/
theorem isEvenlyCovered (hb : IsPathConnectedEvenlyCovered p b) :
    IsEvenlyCovered p b (p ⁻¹' {b}) := by
  rcases hb with ⟨hdiscrete, V, hbV, hVOpen, _hVPathConnected, hpVOpen, H, hH⟩
  exact ⟨hdiscrete, V, hbV, hVOpen, hpVOpen, H, hH⟩

end IsPathConnectedEvenlyCovered

/-- For a map `p : E → B` from the total space `E` to the base space `B`, a fundamental
neighborhood of `b` is an open, path-connected set `V` containing `b` with open preimage.
The fiber `p ⁻¹' {b}` is discrete, and a homeomorphism from `p ⁻¹' V` to
`V × (p ⁻¹' {b})` identifies `p` over `V` with the first projection. -/
def IsFundamentalNeighborhood (p : E → B) (b : B) (V : Set B) : Prop :=
  DiscreteTopology (p ⁻¹' {b}) ∧
    b ∈ V ∧ IsOpen V ∧ IsPathConnected V ∧ IsOpen (p ⁻¹' V) ∧
    ∃ H : p ⁻¹' V ≃ₜ V × (p ⁻¹' {b}), ∀ e, (H e).1.1 = p e

namespace IsFundamentalNeighborhood

variable {p : E → B} {b : B} {V : Set B}

/-- A fundamental neighborhood supplies the chosen witness for
`IsPathConnectedEvenlyCovered p b`. -/
theorem isPathConnectedEvenlyCovered (hV : IsFundamentalNeighborhood p b V) :
    IsPathConnectedEvenlyCovered p b := by
  rcases hV with ⟨hdiscrete, hbV, hVOpen, hVPathConnected, hpVOpen, H, hH⟩
  exact ⟨hdiscrete, V, hbV, hVOpen, hVPathConnected, hpVOpen, H, hH⟩

/-- A fundamental neighborhood is, in particular, an evenly covered neighborhood with fiber
`p ⁻¹' {b}`. -/
theorem isEvenlyCovered (hV : IsFundamentalNeighborhood p b V) :
    IsEvenlyCovered p b (p ⁻¹' {b}) :=
  hV.isPathConnectedEvenlyCovered.isEvenlyCovered

/-- A point has a path-connected evenly covered neighborhood exactly when it admits some
fundamental neighborhood. -/
theorem exists_iff : IsPathConnectedEvenlyCovered p b ↔ ∃ V, IsFundamentalNeighborhood p b V := by
  constructor
  · rintro ⟨hdiscrete, V, hbV, hVOpen, hVPathConnected, hpVOpen, H, hH⟩
    exact ⟨V, hdiscrete, hbV, hVOpen, hVPathConnected, hpVOpen, H, hH⟩
  · rintro ⟨V, hV⟩
    exact hV.isPathConnectedEvenlyCovered

end IsFundamentalNeighborhood

/-- A path-connected covering map is surjective and every point of the base has a
path-connected evenly covered neighborhood. -/
def IsPathConnectedCoveringMap (p : E → B) : Prop :=
  Function.Surjective p ∧ ∀ b : B, IsPathConnectedEvenlyCovered p b

namespace IsPathConnectedCoveringMap

variable {p : E → B}

/-- A path-connected covering map is surjective. -/
theorem surjective (hp : IsPathConnectedCoveringMap p) : Function.Surjective p := hp.1

/-- A path-connected covering map is a covering map in the sense of `IsCoveringMap`. -/
theorem isCoveringMap (hp : IsPathConnectedCoveringMap p) : IsCoveringMap p := by
  intro b
  exact (hp.2 b).isEvenlyCovered

end IsPathConnectedCoveringMap

namespace IsCoveringMap

variable {p : E → B} [LocallyPathConnectedSpace B]

/-- In a locally path-connected base, a surjective covering map has path-connected evenly covered
neighborhoods at every point of the base. -/
theorem isPathConnectedCoveringMap (hp : IsCoveringMap p)
    (hsurj : Function.Surjective p) : IsPathConnectedCoveringMap p := by
  refine ⟨hsurj, fun b ↦ ?_⟩
  have hpb := hp b
  have hbFiber : Nonempty (p ⁻¹' ({b} : Set B)) := by
    rcases hsurj b with ⟨e, rfl⟩
    exact ⟨⟨e, rfl⟩⟩
  let t : Bundle.Trivialization (p ⁻¹' ({b} : Set B)) p := hpb.toTrivialization
  have hbBase : b ∈ t.baseSet := hpb.mem_toTrivialization_baseSet
  let V : Set B := pathComponentIn t.baseSet b
  have hVBase : V ⊆ t.baseSet := pathComponentIn_subset
  have hbV : b ∈ V := mem_pathComponentIn_self hbBase
  have hVOpen : IsOpen V := t.open_baseSet.pathComponentIn b
  have hVPath : IsPathConnected V := isPathConnected_pathComponentIn hbBase
  refine ⟨hpb.discreteTopology_fiber, V, hbV, hVOpen, hVPath,
    hVOpen.preimage hp.continuous, t.preimageHomeomorph hVBase, ?_⟩
  intro e
  simp only [Bundle.Trivialization.preimageHomeomorph_apply]

end IsCoveringMap
