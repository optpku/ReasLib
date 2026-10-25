/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
-/

module

public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Data.Real.Basic

/-!
# Segments in real vector spaces

Membership in closed segments of real vector spaces, characterized by a one-parameter
affine combination, and open segments with the left endpoint removed.
-/

universe u

/-- Membership in the closed segment between two points of a real vector space is
characterized by the one-parameter affine combination `α • x + (1 - α) • y`, with
`α ∈ [0, 1]`. -/
public theorem mem_segment_iff_exists_real {E : Type u} [AddCommGroup E] [Module ℝ E] {x y z : E} :
    z ∈ segment ℝ x y ↔
      ∃ α : ℝ, α ∈ Set.Icc (0 : ℝ) 1 ∧ α • x + (1 - α) • y = z := by
  rw [segment_symm ℝ x y, segment_eq_image ℝ y x, Set.mem_image]
  constructor
  · rintro ⟨α, hα, hz⟩
    exact ⟨α, hα, by simpa [add_comm] using hz⟩
  · rintro ⟨α, hα, hz⟩
    exact ⟨α, hα, by simpa [add_comm] using hz⟩

section

variable {E : Type u} [AddCommGroup E] [Module ℝ E]

/-- The open segment between two points with the left endpoint removed. -/
@[expose] public def openLineSegment (x y : E) : Set E :=
  openSegment ℝ x y \ {x}

/-- For distinct endpoints, removing the left endpoint does not change the open segment. -/
public theorem openLineSegment_eq_openSegment {x y : E} (hxy : x ≠ y) :
    openLineSegment x y = openSegment ℝ x y := by
  rw [openLineSegment, Set.diff_singleton_eq_self]
  simpa [left_mem_openSegment_iff] using hxy

/-- For distinct endpoints, membership in the endpoint-deleted open segment is characterized
by the affine combination `α • x + (1 - α) • y` with `α ∈ (0, 1)`. -/
public theorem mem_openLineSegment_iff {x y z : E} (hxy : x ≠ y) :
    z ∈ openLineSegment x y ↔
      ∃ α : ℝ, α ∈ Set.Ioo (0 : ℝ) 1 ∧ α • x + (1 - α) • y = z := by
  rw [openLineSegment_eq_openSegment hxy, openSegment_symm ℝ x y, openSegment_eq_image ℝ y x,
    Set.mem_image]
  constructor
  · rintro ⟨α, hα, hz⟩
    exact ⟨α, hα, by simpa [add_comm] using hz⟩
  · rintro ⟨α, hα, hz⟩
    exact ⟨α, hα, by simpa [add_comm] using hz⟩

/-- The endpoint-deleted open segment from a point to itself is empty. -/
public theorem openLineSegment_self (x : E) :
    openLineSegment x x = (∅ : Set E) := by
  simp [openLineSegment]

end
