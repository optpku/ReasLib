/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
-/

module

public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Separation.Hausdorff
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Images of subsets inside compact sets

For a continuous map between Hausdorff spaces, taking the image commutes
with taking the closure of a subset contained in a compact set.

The module also proves that a map continuous on a compact set `K` has the same
image on a subset `S` as on the fiberwise maximizers in `S` of a continuous
real-valued function positive on `S` and zero on `K \ S`. Each fiber meeting
`S` has a positive maximum on the corresponding compact fiber in `K`, so
a maximizer belongs to `S`.
-/

public section

open Set Filter
open scoped Topology

/-- A positive continuous barrier that vanishes on the omitted
part of a compact set has a maximizer in the original set on every nonempty fiber. -/
lemma IsCompact.image_eq_image_fiber_maximizers {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space X] [T2Space Y] {K S : Set X} {project : X → Y} {barrier : X → ℝ}
    (hK : IsCompact K) (hSK : S ⊆ K) (hProject : ContinuousOn project K)
    (hBarrier : ContinuousOn barrier K) (hPos : ∀ x ∈ S, 0 < barrier x)
    (hZero : ∀ x ∈ K \ S, barrier x = 0) :
    project '' S = project '' {x ∈ S | ∀ y ∈ S, project y = project x → barrier y ≤ barrier x} := by
  refine Subset.antisymm ?_ (image_mono fun _ hx ↦ hx.1)
  rintro value ⟨point, hPoint, hValue⟩
  -- Maximize on the whole compact fiber; the original point makes the maximum positive.
  let fiber := {x ∈ K | project x = value}
  have hFiber : IsCompact fiber :=
    hK.of_isClosed_subset (hK.isClosed.isClosed_eq hProject continuousOn_const) (fun _ hx ↦ hx.1)
  have hPointFiber : point ∈ fiber := ⟨hSK hPoint, hValue⟩
  obtain ⟨maximizer, hm, hMax⟩ :=
    hFiber.exists_isMaxOn ⟨point, hPointFiber⟩ (hBarrier.mono fun _ hx ↦ hx.1)
  have hPositive := (hPos point hPoint).trans_le (hMax hPointFiber)
  -- A maximizer outside the piece would have value zero, contradicting positivity.
  have hMem : maximizer ∈ S := by
    by_contra hOutside
    exact hPositive.ne' (hZero maximizer ⟨hm.1, hOutside⟩)
  exact ⟨maximizer, ⟨hMem, fun y hy heq ↦ hMax ⟨hSK hy, heq.trans hm.2⟩⟩, hm.2⟩

/-- Compact enclosure lifts every limit point of a
continuous image to a limit point of the original set. -/
lemma IsCompact.closure_image_eq_of_subset {X Y : Type*}
    [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] [T2Space Y]
    {A K : Set X} {project : X → Y} (hK : IsCompact K) (hA : A ⊆ K)
    (hProject : Continuous project) : closure (project '' A) = project '' closure A := by
  -- The closure is compact inside the compact enclosure.
  have hCompact : IsCompact (closure A) :=
    hK.of_isClosed_subset isClosed_closure (closure_minimal hA hK.isClosed)
  exact (image_closure_of_isCompact hCompact hProject.continuousOn).symm
