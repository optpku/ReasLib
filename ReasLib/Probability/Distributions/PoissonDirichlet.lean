/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Distributions.GEM
public import ReasLib.Probability.RankedRearrangement
public import Mathlib.Probability.HasLaw

/-!
# The Poisson–Dirichlet distribution

The Poisson–Dirichlet law is the image of the GEM stick-breaking law under
decreasing rearrangement of the masses. Its probability on a measurable set
of mass partitions is the GEM probability of the preimage. Applying the same
rearrangement to a random sequence with GEM law gives a random mass partition
with Poisson–Dirichlet law.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 24.
-/

public section

open MeasureTheory

noncomputable section

namespace ProbabilityTheory

/-- The Poisson--Dirichlet distribution `PD_{α,θ}` is the law of the
ranked rearrangement of a `GEM_{α,θ}` stick-breaking sequence. -/
@[expose] noncomputable def poissonDirichletDistribution (α θ : ℝ) (hα_nonneg : 0 ≤ α)
    (hα_lt_one : α < 1) (hθα : -α < θ) : ProbabilityMeasure MassPartition :=
  (gemDistribution α θ hα_nonneg hα_lt_one hθα).map rankedRearrangement

-- Proof sketch: unfold `poissonDirichletDistribution` as the pushforward of `gemDistribution` by
-- `rankedRearrangement`, then apply `ProbabilityMeasure.map_apply`.
/-- The Poisson--Dirichlet law evaluates measurable sets by pulling them back along the canonical
ranked-rearrangement map. -/
theorem poissonDirichletDistribution_apply (α θ : ℝ) (hα_nonneg : 0 ≤ α) (hα_lt_one : α < 1)
    (hθα : -α < θ) {A : Set MassPartition} (hA : MeasurableSet A) :
    poissonDirichletDistribution α θ hα_nonneg hα_lt_one hθα A =
      gemDistribution α θ hα_nonneg hα_lt_one hθα (rankedRearrangement ⁻¹' A) := by
  simpa [poissonDirichletDistribution] using
    (gemDistribution α θ hα_nonneg hα_lt_one hθα).map_apply
      measurable_rankedRearrangement.aemeasurable hA

-- Proof sketch: use the uniqueness of ranked rearrangements to identify `X` almost everywhere with
-- `rankedRearrangement ∘ Z`, then push forward the `GEM_{α,θ}` law along
-- `rankedRearrangement`.
/-- Any random ranked rearrangement of a `GEM_{α,θ}` sequence has the canonical
`PD_{α,θ}` law. -/
theorem hasLaw_poissonDirichletDistribution_of_hasLaw_gemDistribution
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → MassPartition} {Z : Ω → ℕ → ℝ}
    (α θ : ℝ) (hα_nonneg : 0 ≤ α) (hα_lt_one : α < 1) (hθα : -α < θ)
    (hZ : HasLaw Z (gemDistribution α θ hα_nonneg hα_lt_one hθα : Measure (ℕ → ℝ)) P)
    (hX_ranked : ∀ᵐ ω ∂P, IsRankedRearrangement (X ω) (Z ω)) :
    HasLaw X (poissonDirichletDistribution α θ hα_nonneg hα_lt_one hθα : Measure MassPartition) P := by
  -- Proof comment: first transport the `GEM` law along the canonical ranked map.
  have hRankedLaw :
      HasLaw rankedRearrangement
        (poissonDirichletDistribution α θ hα_nonneg hα_lt_one hθα : Measure MassPartition)
        (gemDistribution α θ hα_nonneg hα_lt_one hθα : Measure (ℕ → ℝ)) := by
    refine ⟨measurable_rankedRearrangement.aemeasurable, ?_⟩
    rfl
  have hComp :
      HasLaw (fun ω ↦ rankedRearrangement (Z ω))
        (poissonDirichletDistribution α θ hα_nonneg hα_lt_one hθα : Measure MassPartition) P :=
    HasLaw.comp hRankedLaw hZ
  -- Proof comment: the almost sure ranked-rearrangement hypothesis identifies `X` with that
  -- canonical image, so `HasLaw.congr` finishes the transport.
  have hX_eq :
      X =ᵐ[P] fun ω ↦ rankedRearrangement (Z ω) := by
    filter_upwards [hX_ranked] with ω hω
    symm
    exact rankedRearrangement_eq_of_isRankedRearrangement hω
  exact hComp.congr hX_eq

end ProbabilityTheory
