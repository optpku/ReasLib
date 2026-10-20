module

public import ReasLib.Analysis.Normed.HalfSquaredDiameter
public import Mathlib.Analysis.Normed.Module.Basic

universe u

@[expose] public noncomputable section

variable {E : Type u} [NormedAddCommGroup E]

/- Set.HasHalfSquaredDiameterBound -/
#check (Set.HasHalfSquaredDiameterBound : Set E → ℝ → Prop)

/- Set.HasHalfSquaredDiameterBound.bound -/
#check (Set.HasHalfSquaredDiameterBound.bound :
  ∀ {C : Set E} {Θ : ℝ}, C.HasHalfSquaredDiameterBound Θ →
    ∀ {x y : E}, x ∈ C → y ∈ C →
      (1 / 2 : ℝ) * ‖x - y‖ ^ (2 : ℕ) ≤ Θ)

/- exists_half_squared_diameter_bound_of_isCompact -/
#check (exists_half_squared_diameter_bound_of_isCompact :
  ∀ (C : Set E), IsCompact C → ∃ Θ : ℝ, C.HasHalfSquaredDiameterBound Θ)

/- half_sqdist_to_optimal_point_le_of_half_squared_diameter_bound -/
#check (half_sqdist_to_optimal_point_le_of_half_squared_diameter_bound :
  ∀ (C XStar : Set E) {Θ : ℝ}, XStar ⊆ C → C.HasHalfSquaredDiameterBound Θ →
    ∀ (x0 : C) {xStar : E}, xStar ∈ XStar →
      (1 / 2 : ℝ) * ‖(x0 : E) - xStar‖ ^ (2 : ℕ) ≤ Θ)

end
