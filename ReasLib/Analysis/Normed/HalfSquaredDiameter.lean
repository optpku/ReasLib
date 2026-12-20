/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Normed.Group.Continuity
public import Mathlib.Analysis.Normed.Group.Uniform
public import Mathlib.Topology.Order.Compact

/-!
# Half-squared diameter bounds

`Set.HasHalfSquaredDiameterBound` gives a common upper bound on half the
squared distance between any two members of a set. Every compact set in a
normed additive group admits such a bound, by continuity of the squared
distance on the product of the set with itself. The same bound applies
when one point is chosen from a subset, such as a set of minimizers.

## References

* Amir Beck, *First-Order Methods in Optimization*, Chapter 8.
-/

universe u

@[expose] public noncomputable section

variable {E : Type u} [NormedAddCommGroup E]

namespace Set

/-- A set has half-squared-diameter bound `Θ` when half the squared norm of the difference
of every pair of its members is at most `Θ`. -/
def HasHalfSquaredDiameterBound (C : Set E) (Θ : ℝ) : Prop :=
  ∀ ⦃x y : E⦄, x ∈ C → y ∈ C → (1 / 2 : ℝ) * ‖x - y‖ ^ (2 : ℕ) ≤ Θ

/-- A half-squared-diameter bound bounds half the squared norm of the difference of any
two members of the set. -/
theorem HasHalfSquaredDiameterBound.bound
    {C : Set E} {Θ : ℝ} (hΘ : C.HasHalfSquaredDiameterBound Θ)
    {x y : E} (hx : x ∈ C) (hy : y ∈ C) :
    (1 / 2 : ℝ) * ‖x - y‖ ^ (2 : ℕ) ≤ Θ :=
  hΘ hx hy

end Set

/-- Every compact set admits a real half-squared-diameter bound. -/
theorem exists_half_squared_diameter_bound_of_isCompact
    (C : Set E) (hC_compact : IsCompact C) :
    ∃ Θ : ℝ, C.HasHalfSquaredDiameterBound Θ := by
  let φ : E × E → ℝ := fun p ↦ (1 / 2 : ℝ) * ‖p.1 - p.2‖ ^ (2 : ℕ)
  have hdiff_cont : Continuous (fun p : E × E ↦ p.1 - p.2) :=
    continuous_fst.sub continuous_snd
  have hφ_cont : Continuous φ := by
    simpa [φ] using! continuous_const.mul ((continuous_norm.comp hdiff_cont).pow 2)
  have hφ_on : ContinuousOn φ (C ×ˢ C) := hφ_cont.continuousOn
  obtain ⟨Θ, hΘ⟩ :=
    bddAbove_def.mp (IsCompact.bddAbove_image (hC_compact.prod hC_compact) hφ_on)
  refine ⟨Θ, ?_⟩
  intro x y hx hy
  have hxy : φ (x, y) ∈ φ '' (C ×ˢ C) := by
    exact ⟨(x, y), ⟨hx, hy⟩, rfl⟩
  simpa [φ] using hΘ (φ (x, y)) hxy

/-- A half-squared-diameter bound on a set bounds half the squared norm of the difference
between a point of that set and a member of any subset. -/
theorem half_sqdist_to_optimal_point_le_of_half_squared_diameter_bound
    (C XStar : Set E) {Θ : ℝ}
    (hXStar_subset : XStar ⊆ C)
    (hΘ : C.HasHalfSquaredDiameterBound Θ)
    (x0 : C) {xStar : E} (hxStar : xStar ∈ XStar) :
    (1 / 2 : ℝ) * ‖(x0 : E) - xStar‖ ^ (2 : ℕ) ≤ Θ :=
  hΘ.bound x0.property (hXStar_subset hxStar)

end
