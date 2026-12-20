/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Dynamics.Ergodic.Function
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import ReasLib.MeasureTheory.MeasurableSpace.Invariants

/-!
# Ergodicity and invariant observables

For a measure-preserving self-map of a probability space, ergodicity is
equivalent to every real function measurable with respect to the invariant
σ-algebra being almost surely constant. Indicators of invariant events give
the converse implication.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 20.
-/

open scoped MeasureTheory

namespace MeasureTheory

universe u

/-- A measure-preserving self-map `τ` of a probability space is ergodic if and only if every
real-valued function measurable for the invariant σ-algebra of `τ` is almost surely constant. -/
public theorem ergodic_iff_ae_eq_const_of_measurable_invariants
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {τ : Ω → Ω}
    (hτ : MeasurePreserving τ P P) :
    Ergodic τ P ↔
      ∀ ⦃f : Ω → ℝ⦄, Measurable[MeasurableSpace.invariants τ] f →
        ∃ c : ℝ, f =ᵐ[P] fun _ ↦ c := by
  constructor
  · intro h_ergodic f hf_inv
    -- Invariant-σ-algebra measurability gives ambient measurability and pointwise invariance.
    have hf : Measurable f := (MeasurableSpace.measurable_invariants_dom.mp hf_inv).1
    exact h_ergodic.toPreErgodic.ae_eq_const_of_ae_eq_comp hf <|
      MeasurableSpace.comp_eq_of_measurable_invariants hf_inv
  · intro h_const
    refine Ergodic.of_preimage_eq hτ ?_
    intro s hs hs_inv
    -- Test the constancy hypothesis on the indicator of a strictly invariant measurable set.
    let g : Ω → ℝ := s.indicator (fun _ ↦ (1 : ℝ))
    have hg_meas : Measurable g := Measurable.indicator measurable_const hs
    have hg_comp : g ∘ τ = g := by
      funext x
      have hmem : τ x ∈ s ↔ x ∈ s := by
        change x ∈ τ ⁻¹' s ↔ x ∈ s
        rw [hs_inv]
      by_cases hx : x ∈ s
      · have hτx : τ x ∈ s := by
          exact hmem.mpr hx
        simp [g, hx, hτx]
      · have hτx : τ x ∉ s := by
          intro hτx
          exact hx (hmem.mp hτx)
        simp [g, hx, hτx]
    obtain ⟨c, hc⟩ := h_const
      ((MeasurableSpace.measurable_invariants_iff_comp_eq hg_meas).2 hg_comp)
    rw [Filter.eventuallyEmptyOrUniv_iff]
    by_cases hc1 : c = 1
    · left
      filter_upwards [hc] with x hx
      by_contra hx'
      apply (zero_ne_one : (0 : ℝ) ≠ 1)
      simpa only [g, Set.indicator_of_notMem hx', hc1] using hx
    · right
      filter_upwards [hc] with x hx hx'
      exact hc1 <| by simpa [g, hx'] using hx.symm

end MeasureTheory
