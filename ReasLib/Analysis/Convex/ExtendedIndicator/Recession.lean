module

public import ReasLib.Analysis.Convex.ExtendedIndicator
public import ReasLib.Analysis.Convex.RecessionCone.Basic

public section

universe u

variable {α : Type u}

/-- The extended indicator is nonpositive at a point exactly when the point belongs to the set. -/
theorem extendedIndicator_le_zero_iff {C : Set α} {x : α} :
    extendedIndicator C x ≤ 0 ↔ x ∈ C := by
  by_cases hx : x ∈ C <;> simp [hx]

/-- A direction is a recession direction of a set exactly when the extended indicator is
nonincreasing under every nonnegative step along that direction. -/
theorem Set.mem_rayRecessionCone_iff_extendedIndicator_ray_le [Add α] [SMul ℝ α]
    {C : Set α} {d : α} :
    d ∈ Set.rayRecessionCone ℝ C ↔
      ∀ x : α, ∀ t : ℝ, 0 ≤ t →
        extendedIndicator C (x + t • d) ≤ extendedIndicator C x := by
  rw [Set.mem_rayRecessionCone_iff]
  constructor
  · intro hd x t ht
    by_cases hx : x ∈ C
    · rw [extendedIndicator_of_mem (hd hx t ht), extendedIndicator_of_mem hx]
    · rw [extendedIndicator_of_not_mem hx]
      exact le_top
  · intro h x hx t ht
    apply extendedIndicator_le_zero_iff.mp
    simpa only [extendedIndicator_of_mem hx] using h x t ht
