/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Probability.CDF

/-!
# Discrete real random variables

A real random variable has a discrete law when its distribution is the measure of a probability
mass function, whose canonical masses are the measures of its fibers. The cumulative distribution
function sums the real masses at or below each threshold, and its jump at the threshold equals the
real mass there.
-/

public section

open MeasureTheory
open scoped BigOperators

namespace ProbabilityTheory

universe u

/-- A real random variable is discrete when its law is the measure associated to a probability
mass function on `ℝ`. -/
abbrev IsDiscreteRandomVariable
    {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω → ℝ) : Prop :=
  HasDiscreteLaw μ X

/-- A discrete real random variable admits a probability mass function whose measure is its law,
and conversely. -/
theorem isDiscreteRandomVariable_iff
    {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ} :
    IsDiscreteRandomVariable μ X ↔
      ∃ p : PMF ℝ, HasLaw X p.toMeasure μ :=
  hasDiscreteLaw_iff

section

variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ}

/- vogel | Chap04.Definition_4_2 | ComputationalMethodsInverseProblems_Vogel_2002.Chap04.Definition_4_2.DiscreteRandomVariable -/
#check (_root_.ProbabilityTheory.HasDiscreteLaw : Measure Ω → (Ω → ℝ) → Prop)

#check (_root_.ProbabilityTheory.hasDiscreteLaw_iff :
  HasDiscreteLaw μ X ↔ ∃ p : PMF ℝ, HasLaw X p.toMeasure μ)

#check (_root_.ProbabilityTheory.HasDiscreteLaw.pmf :
  HasDiscreteLaw μ X → PMF ℝ)

#check (_root_.ProbabilityTheory.HasDiscreteLaw.hasLaw_pmf :
  ∀ hX : HasDiscreteLaw μ X, HasLaw X hX.pmf.toMeasure μ)

#check (_root_.ProbabilityTheory.HasDiscreteLaw.pmf_apply :
  ∀ (hX : HasDiscreteLaw μ X) (x : ℝ), hX.pmf x = μ {ω | X ω = x})

#check (_root_.PMF.cdf_toMeasure_eq_tsum :
  ∀ (p : PMF ℝ) (x : ℝ),
    cdf p.toMeasure x = ∑' y, (Set.Iic x).indicator (fun t ↦ (p t).toReal) y)

#check (_root_.ProbabilityTheory.HasDiscreteLaw.cdf_map_eq_tsum :
  ∀ (hX : HasDiscreteLaw μ X) (x : ℝ),
    cdf (Measure.map X μ) x = ∑' y, (Set.Iic x).indicator (fun t ↦ (hX.pmf t).toReal) y)

#check (_root_.PMF.cdf_toMeasure_sub_leftLim :
  ∀ (p : PMF ℝ) (x : ℝ),
    cdf p.toMeasure x - Function.leftLim (cdf p.toMeasure) x = (p x).toReal)

#check (_root_.ProbabilityTheory.HasDiscreteLaw.cdf_map_sub_leftLim :
  ∀ (hX : HasDiscreteLaw μ X) (x : ℝ),
    cdf (Measure.map X μ) x - Function.leftLim (cdf (Measure.map X μ)) x = (hX.pmf x).toReal)

end

end ProbabilityTheory
