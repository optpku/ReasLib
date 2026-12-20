/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Subdifferential

/-!
# Subgradients at constrained maximizers

An algebraic subgradient at a point where an extended-real-valued function attains a
finite maximum over a set also attains its own maximum over that set at the same
point. When the point is feasible, the subgradient therefore belongs to the normal
cone of the constraint set. A strictly lower function value anywhere rules out the
zero subgradient.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 32.
-/

@[expose] public section

variable {E : Type*} [AddCommGroup E] [Module ℝ E]
variable {C : Set E} {f : E → EReal} {x : E} {g : Module.Dual ℝ E}

/-- A subgradient of a function at a finite maximizer also attains its maximum over the set
at that point. -/
theorem IsMaxOn.dual_of_mem_subdifferential (hmax : IsMaxOn f C x)
    (hg : g ∈ subdifferential f x) (hbot : f x ≠ ⊥) : IsMaxOn g C x := by
  intro y hy
  obtain ⟨hx, hineq⟩ := mem_subdifferential.mp hg
  have hle : f x + (g (y - x) : EReal) ≤ f x := (hineq y).trans (hmax hy)
  have hle' : f x + (g (y - x) : EReal) ≤ f x + (0 : ℝ) := by simpa using hle
  rw [← EReal.coe_toReal (ne_of_lt hx) hbot] at hle'
  have hnonpos := EReal.coe_le_coe_iff.mp
    ((EReal.addLECancellable_coe (f x).toReal).add_le_add_iff_left.mp hle')
  exact sub_nonpos.mp (by simpa only [map_sub] using hnonpos)

/-- A subgradient at a feasible finite maximizer is a normal functional to the constraint set. -/
theorem IsMaxOn.mem_normal_cone_of_mem_subdifferential (hmax : IsMaxOn f C x)
    (hx : x ∈ C) (hg : g ∈ subdifferential f x) (hbot : f x ≠ ⊥) :
    g ∈ normal_cone C x :=
  mem_normal_cone_iff.mpr ⟨hx, fun y hy ↦ by
    rw [map_sub]
    exact sub_nonpos.mpr (hmax.dual_of_mem_subdifferential hg hbot hy)⟩

/-- A subgradient is nonzero if the function assumes a strictly smaller value elsewhere. -/
theorem ne_zero_of_mem_subdifferential_of_lt (hg : g ∈ subdifferential f x)
    {y : E} (hy : f y < f x) : g ≠ 0 := by
  rintro rfl
  exact hy.not_ge (by simpa using (mem_subdifferential.mp hg).2 y)
