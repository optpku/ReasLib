/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ze Yuan, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Topology.Covering.PathConnected

/-!
# Homeomorphisms and compact-source covering maps

A homeomorphism gives a covering map with a globally trivial singleton fiber.
A local homeomorphism from a compact Hausdorff space to a Hausdorff space is
also a covering map, possibly with empty fibers. If the source is nonempty and
the target is preconnected and locally path connected, the image is the whole
target and the covering admits path-connected evenly covered neighborhoods.

## References

* J. Peter May, *A Concise Course in Algebraic Topology*, Chapter 3, Section 9.
-/

public section

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

namespace Homeomorph

/-- Every homeomorphism is a covering map, with a global trivialization whose fiber is a
singleton. -/
theorem isCoveringMap (h : X ≃ₜ Y) : IsCoveringMap h := by
  have hf : Continuous (fun x : X ↦ ((h x, ()) : Y × Unit)) := by
    simpa using
      h.continuous.prodMk (continuous_const : Continuous fun _ : X ↦ (() : Unit))
  have hg : Continuous (fun yp : Y × Unit ↦ h.symm yp.1) := by
    fun_prop
  let t : Bundle.Trivialization Unit h := by
    refine
      { toFun := fun x ↦ (h x, ())
        invFun := fun yp : Y × Unit ↦ h.symm yp.1
        source := (_root_.Set.univ : Set X)
        target := (_root_.Set.univ : Set Y) ×ˢ (_root_.Set.univ : Set Unit)
        map_source' := ?_
        map_target' := ?_
        left_inv' := ?_
        right_inv' := ?_
        open_source := isOpen_univ
        open_target := isOpen_univ.prod isOpen_univ
        continuousOn_toFun := Continuous.continuousOn hf
        continuousOn_invFun := Continuous.continuousOn hg
        baseSet := (_root_.Set.univ : Set Y)
        open_baseSet := isOpen_univ
        source_eq := rfl
        target_eq := rfl
        proj_toFun := by intro x hx; rfl }
    · intro x hx
      simp [Set.mem_univ]
    · intro yp hyp
      simp [Set.mem_univ]
    · intro x hx
      simp
    · rintro ⟨y, u⟩ hyp
      cases u
      simp
  exact IsCoveringMap.mk h (fun _ ↦ Unit) (fun _ ↦ t) fun _ ↦ by simp [t]

/-- Every homeomorphism onto a locally path-connected space is a path-connected covering map. -/
theorem isPathConnectedCoveringMap [LocallyPathConnectedSpace Y] (h : X ≃ₜ Y) :
    IsPathConnectedCoveringMap h :=
  h.isCoveringMap.isPathConnectedCoveringMap h.surjective

end Homeomorph

namespace IsLocalHomeomorph

/-- A local homeomorphism from a compact Hausdorff space to a Hausdorff space is a covering
map, allowing empty fibers. -/
theorem isCoveringMap_of_compact [CompactSpace X] [T2Space X] [T2Space Y] {f : X → Y}
    (hf : IsLocalHomeomorph f) : IsCoveringMap f :=
  isLocalHomeomorph_iff_isCoveringMap.mp hf

/-- A local homeomorphism from a nonempty compact Hausdorff space to a preconnected,
locally path-connected Hausdorff space is surjective and has path-connected evenly covered
neighborhoods at every point of the target. -/
theorem isPathConnectedCoveringMap_of_compact [CompactSpace X] [Nonempty X] [T2Space X]
    [PreconnectedSpace Y] [LocallyPathConnectedSpace Y] [T2Space Y] {f : X → Y}
    (hf : IsLocalHomeomorph f) : IsPathConnectedCoveringMap f := by
  have hRangeClosed : IsClosed (Set.range f) := (isCompact_range hf.continuous).isClosed
  have hRangeOpen : IsOpen (Set.range f) := hf.isOpenMap.isOpen_range
  have hRangeNonempty : (Set.range f).Nonempty := by
    obtain ⟨x⟩ := ‹Nonempty X›
    exact ⟨f x, ⟨x, rfl⟩⟩
  have hsurj : Function.Surjective f := by
    rw [← Set.range_eq_univ]
    exact IsClopen.eq_univ ⟨hRangeClosed, hRangeOpen⟩ hRangeNonempty
  exact hf.isCoveringMap_of_compact.isPathConnectedCoveringMap hsurj

end IsLocalHomeomorph
