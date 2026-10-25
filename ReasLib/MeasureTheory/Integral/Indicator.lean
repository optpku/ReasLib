/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
-/

module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Add

@[expose] public section

namespace MeasureTheory

/-- The lower integral of a function multiplied by the indicator of an arbitrary set. -/
noncomputable def indicatorLIntegral {X : Type*} [MeasurableSpace X] (μ : MeasureTheory.Measure X)
    (Ω : Set X) (f : X → ENNReal) : ENNReal :=
  ∫⁻ x, Set.indicator Ω f x ∂μ

/-- On a measurable set, the indicator integral equals the restricted lower integral. -/
lemma indicatorLIntegral_eq_setLIntegral {X : Type*} [MeasurableSpace X]
    (μ : MeasureTheory.Measure X) {Ω : Set X} (hΩ : MeasurableSet Ω) (f : X → ENNReal) :
    indicatorLIntegral μ Ω f = ∫⁻ x in Ω, f x ∂μ := by
  unfold indicatorLIntegral
  simpa using MeasureTheory.lintegral_indicator hΩ f

/-- Pointwise domination implies domination of indicator integrals. -/
theorem indicatorLIntegral_mono {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (Ω : Set X) {f g : X → ENNReal} (hfg : ∀ x, f x ≤ g x) :
    indicatorLIntegral μ Ω f ≤ indicatorLIntegral μ Ω g := by
  apply lintegral_mono
  intro x
  exact Set.indicator_rel_indicator (by rfl : (0 : ENNReal) ≤ 0) (fun _ => hfg x)

/-- Multiplying a measurable function by a constant scales its indicator integral. -/
theorem indicatorLIntegral_const_mul {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {Ω : Set X} (hΩ : MeasurableSet Ω) {f : X → ENNReal}
    (hf : Measurable f) (c : ENNReal) :
    indicatorLIntegral μ Ω (fun x => c * f x) = c * indicatorLIntegral μ Ω f := by
  unfold indicatorLIntegral
  calc
    ∫⁻ x, Set.indicator Ω (fun x => c * f x) x ∂μ
        = ∫⁻ x, c * Set.indicator Ω f x ∂μ := by
            congr with x
            by_cases hx : x ∈ Ω <;> simp [hx]
    _ = c * ∫⁻ x, Set.indicator Ω f x ∂μ := by
          simpa using lintegral_const_mul c (hf.indicator hΩ)

/-- Functions equal almost everywhere on a set have equal indicator integrals. -/
lemma indicatorLIntegral_congr_aeOn {X : Type*} [MeasurableSpace X]
    (μ : MeasureTheory.Measure X) (Ω : Set X) {u v : X → ENNReal}
    (huv : ∀ᵐ x ∂μ, x ∈ Ω → u x = v x) :
    indicatorLIntegral μ Ω u = indicatorLIntegral μ Ω v := by
  apply lintegral_congr_ae
  filter_upwards [huv] with x hx
  exact Set.indicator_rel_indicator (rfl : (0 : ENNReal) = 0) hx

/-- For nested sets, the smaller indicator integral is the larger integral of the smaller indicator. -/
lemma indicatorLIntegral_indicator_of_subset {X : Type*} [MeasurableSpace X]
    (μ : MeasureTheory.Measure X) {Ω Ω' : Set X} (hΩ'sub : Ω' ⊆ Ω) (u : X → ENNReal) :
    indicatorLIntegral μ Ω' u = indicatorLIntegral μ Ω (Set.indicator Ω' u) := by
  unfold indicatorLIntegral
  rw [Set.indicator_indicator, Set.inter_eq_right.mpr hΩ'sub]

/-- Indicator integrals of nonnegative functions are monotone in the integration set. -/
lemma indicatorLIntegral_mono_set {X : Type*} [MeasurableSpace X]
    (μ : MeasureTheory.Measure X) {Ω Ω' : Set X} (hΩ'sub : Ω' ⊆ Ω) (u : X → ENNReal) :
    indicatorLIntegral μ Ω' u ≤ indicatorLIntegral μ Ω u := by
  unfold indicatorLIntegral
  refine MeasureTheory.lintegral_mono ?_
  intro x
  by_cases hxΩ : x ∈ Ω
  · by_cases hxΩ' : x ∈ Ω'
    · simp [hxΩ, hxΩ']
    · simp [hxΩ, hxΩ']
  · have hxΩ' : x ∉ Ω' := by
      intro hx
      exact hxΩ (hΩ'sub hx)
    simp [hxΩ, hxΩ']

end MeasureTheory
