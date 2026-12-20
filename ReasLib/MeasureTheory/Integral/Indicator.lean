/-
Copyright (c) 2026 Wanli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wanli Ma
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.Analysis.Normed.Group.Real

/-!
# Lower integrals of indicator functions

`indicatorLIntegral` integrates an extended nonnegative function
after setting it to zero off a given set. On measurable sets it
agrees with the lower integral against the restricted measure.
The module proves monotonicity in the integrand and the set,
scaling by constants, and the almost-everywhere vanishing criterion
for a zero integral on a measurable set.

It also defines extension by zero for functions on a set viewed
as a subtype.
-/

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

/-- The indicator-based lower integral over a set is bounded between `0` and `⊤`. -/
private lemma indicatorLIntegral_bounds {X : Type*} [MeasurableSpace X]
    (μ : MeasureTheory.Measure X) (Ω : Set X) (f : X → ENNReal) :
    0 ≤ indicatorLIntegral μ Ω f ∧ indicatorLIntegral μ Ω f ≤ ⊤ := by
  constructor
  · exact bot_le
  · exact le_top

/-- On a measurable set, the indicator-based lower integral of a measurable function
lies between zero and infinity and vanishes exactly when the function is zero almost
everywhere on the set with respect to the ambient measure. -/
theorem indicatorLIntegral_bounds_and_eq_zero_iff {X : Type*} [MeasurableSpace X] (μ : MeasureTheory.Measure X)
    {Ω : Set X} (hΩ : MeasurableSet Ω) {f : X → ENNReal} (hf : Measurable f) :
    (0 ≤ indicatorLIntegral μ Ω f ∧ indicatorLIntegral μ Ω f ≤ ⊤) ∧
      (indicatorLIntegral μ Ω f = 0 ↔ ∀ᵐ x ∂μ, x ∈ Ω → f x = 0) := by
  constructor
  · exact indicatorLIntegral_bounds μ Ω f
  · rw [indicatorLIntegral_eq_setLIntegral μ hΩ f]
    exact MeasureTheory.setLIntegral_eq_zero_iff hΩ hf

/-- Extension by zero of a function on a set to the ambient space. -/
noncomputable def extendByZero {X : Type*} (Ω : Set X) (f : Ω → ENNReal) : X → ENNReal := by
  classical
  exact fun x => if hx : x ∈ Ω then f ⟨x, hx⟩ else 0

/-- On the set, extension by zero equals the original function at the corresponding subtype point. -/
lemma extendByZero_of_mem {X : Type*} (Ω : Set X) (f : Ω → ENNReal)
    {x : X} (hx : x ∈ Ω) : extendByZero Ω f x = f ⟨x, hx⟩ := by
  classical
  simp [extendByZero, hx]

/-- Outside the set, extension by zero vanishes. -/
lemma extendByZero_of_notMem {X : Type*} (Ω : Set X) (f : Ω → ENNReal)
    {x : X} (hx : x ∉ Ω) : extendByZero Ω f x = 0 := by
  classical
  simp [extendByZero, hx]

end MeasureTheory

namespace ProbabilityTheory

/-- The real indicator of a set has bounded range because it takes only the values zero and one. -/
lemma isBounded_range_indicator_one {α : Type*} (A : Set α) :
    Bornology.IsBounded (Set.range (Set.indicator A fun _ : α ↦ (1 : ℝ))) := by
  -- Proof comment: the indicator can only output `0` or `1`, so its range sits inside the union
  -- of those two singleton sets.
  have h01 :
      Set.range (Set.indicator A fun _ : α ↦ (1 : ℝ)) ⊆
        ({(0 : ℝ)} ∪ ({(1 : ℝ)} : Set ℝ)) := by
    intro r hr
    rcases hr with ⟨x, rfl⟩
    by_cases hx : x ∈ A
    · right
      simp [hx]
    · left
      simp [hx]
  have hBound01 :
      Bornology.IsBounded (({(0 : ℝ)} : Set ℝ) ∪ ({(1 : ℝ)} : Set ℝ)) :=
    Bornology.IsBounded.union Bornology.isBounded_singleton Bornology.isBounded_singleton
  exact hBound01.subset h01

end ProbabilityTheory
