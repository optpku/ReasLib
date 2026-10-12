module

public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Data.Real.Basic

/-!
# Segments in real vector spaces

Membership in closed segments of real vector spaces, characterized by a one-parameter
affine combination.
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
