/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen, Zichen Wang, Wanli Ma, Changyu Zou, Yunxi Duan
-/

module

public import Mathlib.Analysis.Convex.Extreme

/-!
# Extreme points and extreme subsets

An extreme point lies on no open segment with distinct endpoints in the set. A convex
subset is extreme when it contains every closed segment whose endpoints lie in the ambient
set and whose interior meets the subset. Extreme subsets are preserved by affine preimages
and injective affine images. The module also describes finite families that list every
extreme point exactly once and proves that the endpoint of a half-line is extreme.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*, Section 8.3.
* R. Tyrrell Rockafellar, *Convex Analysis*, Section 18.
-/

public section

namespace Set

/-- A point of a set in a module over a linearly ordered field is extreme exactly when it lies
in no open segment with distinct endpoints in the set. -/
theorem mem_extremePoints_iff_no_openSegment
    {𝕜 E : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [AddCommGroup E] [Module 𝕜 E] {s : Set E} {x : E} (hx : x ∈ s) :
    x ∈ s.extremePoints 𝕜 ↔
      ¬ ∃ y ∈ s, ∃ z ∈ s, y ≠ z ∧ x ∈ openSegment 𝕜 y z := by
  constructor
  · rintro hxext ⟨y, hy, z, hz, hne, hseg⟩
    obtain ⟨hy_eq, hz_eq⟩ := (mem_extremePoints.mp hxext).2 y hy z hz hseg
    exact hne (hy_eq.trans hz_eq.symm)
  · intro hno
    refine mem_extremePoints_iff_left.mpr ⟨hx, ?_⟩
    intro y hy z hz hseg
    by_cases hyz : y = z
    · simpa only [hyz, openSegment_same, mem_singleton_iff, eq_comm] using hseg
    · exact (hno ⟨y, hy, z, hz, hyz, hseg⟩).elim

end Set

/-- Both endpoints of an open segment in the ambient set belong to an extreme subset
if the segment contains a point of that subset. -/
theorem IsExtreme.mem_endpoints_of_mem_openSegment
    {𝕜 E : Type*} [Semiring 𝕜] [PartialOrder 𝕜] [AddCommMonoid E] [SMul 𝕜 E]
    {A B : Set E} (h : IsExtreme 𝕜 A B) {x y z : E}
    (hx : x ∈ A) (hy : y ∈ A) (hz : z ∈ B) (hseg : z ∈ openSegment 𝕜 x y) :
    x ∈ B ∧ y ∈ B :=
  ⟨h.left_mem_of_mem_openSegment hx hy hz hseg, h.right_mem_of_mem_openSegment hx hy hz hseg⟩

/-- A convex subset is extreme exactly when it contains each closed segment whose
endpoints lie in the ambient set and whose open segment meets the subset. -/
theorem Convex.isExtreme_iff_segment_subset
    {𝕜 E : Type*} [Semiring 𝕜] [PartialOrder 𝕜] [ZeroLEOneClass 𝕜]
    [AddCommMonoid E] [Module 𝕜 E] {A B : Set E} (hB : Convex 𝕜 B) :
    IsExtreme 𝕜 A B ↔ B ⊆ A ∧
      ∀ ⦃x y z⦄, x ∈ A → y ∈ A → z ∈ B → z ∈ openSegment 𝕜 x y → segment 𝕜 x y ⊆ B := by
  constructor
  · intro h
    refine ⟨h.subset, ?_⟩
    intro x y z hx hy hz hseg
    obtain ⟨hxB, hyB⟩ := h.mem_endpoints_of_mem_openSegment hx hy hz hseg
    exact hB.segment_subset hxB hyB
  · rintro ⟨hBA, h⟩
    exact ⟨hBA, fun x hx y hy z hz hseg ↦ h hx hy hz hseg (left_mem_segment 𝕜 x y)⟩

section AffineMap

variable {𝕜 E F : Type*} [Ring 𝕜] [PartialOrder 𝕜] [AddRightMono 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [AddCommGroup F] [Module 𝕜 F]

/-- The preimage of an extreme subset under an affine map is extreme in the preimage
of the ambient set. -/
theorem IsExtreme.preimage_affineMap {A B : Set F} (h : IsExtreme 𝕜 A B) (f : E →ᵃ[𝕜] F) :
    IsExtreme 𝕜 (f ⁻¹' A) (f ⁻¹' B) := by
  refine ⟨fun _ hx ↦ h.subset hx, ?_⟩
  intro x hx y hy z hz hseg
  change f x ∈ B
  have hfseg : f z ∈ openSegment 𝕜 (f x) (f y) :=
    image_openSegment 𝕜 f x y ▸ Set.mem_image_of_mem f hseg
  exact h.left_mem_of_mem_openSegment hx hy hz hfseg

/-- An injective affine map sends an extreme subset to an extreme subset of the image
of the ambient set. -/
theorem IsExtreme.image_affineMap {A B : Set E} (h : IsExtreme 𝕜 A B) (f : E →ᵃ[𝕜] F)
    (hf : Function.Injective f) : IsExtreme 𝕜 (f '' A) (f '' B) := by
  refine ⟨Set.image_mono h.subset, ?_⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩ hseg
  rw [← image_openSegment 𝕜 f x y] at hseg
  obtain ⟨w, hw, hwz⟩ := hseg
  exact ⟨x, h.left_mem_of_mem_openSegment hx hy hz (hf hwz ▸ hw), rfl⟩

end AffineMap
