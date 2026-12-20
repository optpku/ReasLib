/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Topology.Separation.Hausdorff

/-!
# Finite open covers of nearby fibers

Let a map to a Hausdorff space be continuous on a compact set `K`. An open
cover of the part of a fiber lying in `K` has a finite subfamily that covers
every fiber in `K` over some neighborhood of the original value. The image of
the uncovered part of `K` is compact and hence closed, so its complement gives
the required neighborhood.
-/

public section

namespace IsCompact

/-- A finite part of a fiber cover covers all nearby
fibers of a continuous map on a compact enclosure. -/
lemma exists_finset_cover_near_fiber {X Y ι : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space Y] {K : Set X} (hK : IsCompact K)
    {f : X → Y} (hf : ContinuousOn f K) {a : Y}
    {U : ι → Set X} (hOpen : ∀ i, IsOpen (U i))
    (hFiberCover : ∀ x ∈ K, f x = a → ∃ i, x ∈ U i) :
    ∃ (charts : Finset ι) (V : Set Y), IsOpen V ∧ a ∈ V ∧
      ∀ x ∈ K, f x ∈ V → ∃ i ∈ charts, x ∈ U i := by
  classical
  -- Take the fiber in the compact subtype, where it is closed by continuity.
  have hClosedFiber : IsClosed ((fun x : K ↦ f x) ⁻¹' ({a} : Set Y)) :=
    isClosed_singleton.preimage hf.domRestrict
  have hFiber : IsCompact (K ∩ f ⁻¹' {a}) := by
    have hImage : Subtype.val '' ((fun x : K ↦ f x) ⁻¹' ({a} : Set Y)) = K ∩ f ⁻¹' {a} := by
      ext x
      exact ⟨fun ⟨y, hy, hEq⟩ ↦ ⟨hEq ▸ y.property, hEq ▸ hy⟩,
        fun hx ↦ ⟨⟨x, hx.1⟩, hx.2, rfl⟩⟩
    rw [← hImage]
    have hUniv : IsCompact (Set.univ : Set K) := isCompact_iff_isCompact_univ.mp hK
    exact (hUniv.of_isClosed_subset hClosedFiber (Set.subset_univ _)).image
      continuous_subtype_val
  obtain ⟨charts, hCover⟩ := hFiber.elim_finite_subcover U hOpen fun x hx ↦
    Set.mem_iUnion.mpr (hFiberCover x hx.1 hx.2)
  let cover := ⋃ i ∈ charts, U i
  have hCoverOpen : IsOpen cover := isOpen_iUnion fun i ↦ isOpen_iUnion fun _ ↦ hOpen i
  -- Exclude the closed image of the compact uncovered remainder.
  have hClosed := ((hK.diff hCoverOpen).image_of_continuousOn
    (hf.mono Set.sdiff_subset)).isClosed
  have hNot : a ∉ f '' (K \ cover) := by
    rintro ⟨x, hx, hEq⟩
    exact hx.2 (hCover ⟨hx.1, hEq⟩)
  refine ⟨charts, _, hClosed.isOpen_compl, hNot, fun x hx hNear ↦ ?_⟩
  have hIn : x ∈ cover := by
    by_contra hn
    exact hNear ⟨x, ⟨hx, hn⟩, rfl⟩
  simpa only [cover, Set.mem_iUnion, exists_prop] using hIn

end IsCompact
