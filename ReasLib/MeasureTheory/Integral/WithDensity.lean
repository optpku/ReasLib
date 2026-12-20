/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Integration against a density

For a measurable nonnegative density, integrability against the weighted measure is
equivalent to integrability of the product with the density against the original
measure. The two Bochner integrals agree.

On the real line, a continuous nonnegative density gives a measure whose mass on
`(a, b]` is the interval integral of the density when the endpoints are ordered.
This measure is the Lebesgue–Stieltjes measure of the primitive anchored at zero.
-/

public section

open scoped NNReal

namespace MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- For a measurable nonnegative density `f`, a real-valued function `g` is integrable
against the density measure of `μ` if and only if the pointwise product `g * f`
is integrable against `μ`. -/
theorem integrable_withDensity_iff_integrable_mul {f : Ω → ℝ≥0} (hf : Measurable f)
    {g : Ω → ℝ} :
    Integrable g (μ.withDensity fun ω ↦ f ω) ↔ Integrable (fun ω ↦ g ω * (f ω : ℝ)) μ := by
  have h : Integrable g (μ.withDensity fun ω ↦ f ω) ↔
      Integrable (fun ω ↦ f ω • g ω) μ :=
    integrable_withDensity_iff_integrable_smul hf
  simpa only [NNReal.smul_def, smul_eq_mul, mul_comm] using h

/-- The Bochner integral of a real-valued function `g` against the density measure of `μ`
for a measurable nonnegative density `f` equals the integral of the pointwise product
`g * f` against `μ`. -/
theorem integral_withDensity_eq_integral_mul {f : Ω → ℝ≥0} (hf : Measurable f) (g : Ω → ℝ) :
    ∫ ω, g ω ∂(μ.withDensity fun ω ↦ f ω) = ∫ ω, g ω * (f ω : ℝ) ∂μ := by
  have h :
      ∫ ω, g ω ∂(μ.withDensity fun ω ↦ f ω) = ∫ ω, f ω • g ω ∂μ :=
    _root_.integral_withDensity_eq_integral_smul hf g
  simpa only [NNReal.smul_def, smul_eq_mul, mul_comm] using h

open scoped ENNReal

/-- For ordered endpoints, Lebesgue measure with a continuous nonnegative density assigns
`(a, b]` the interval integral of that density. -/
private theorem withDensity_ofReal_apply_Ioc_of_le (f : ℝ → ℝ) (hf : Continuous f)
    (hf_nonneg : ∀ x, 0 ≤ f x) {a b : ℝ} (hab : a ≤ b) :
    (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (Set.Ioc a b) =
      ENNReal.ofReal (∫ x in a..b, f x ∂volume) := by
  have h_integrable : IntegrableOn f (Set.Ioc a b) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1 (hf.intervalIntegrable a b)
  have h_nonneg : 0 ≤ᵐ[volume.restrict (Set.Ioc a b)] f :=
    Filter.Eventually.of_forall hf_nonneg
  rw [withDensity_apply _ measurableSet_Ioc]
  rw [← ofReal_integral_eq_lintegral_ofReal h_integrable h_nonneg]
  rw [intervalIntegral.integral_of_le hab]

/-- Lebesgue measure with a continuous nonnegative density assigns `(a, b]` the
`ENNReal.ofReal` of the oriented interval integral of that density, for any endpoints. -/
theorem withDensity_ofReal_apply_Ioc (f : ℝ → ℝ) (hf : Continuous f)
    (hf_nonneg : ∀ x, 0 ≤ f x) (a b : ℝ) :
    (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (Set.Ioc a b) =
      ENNReal.ofReal (∫ x in a..b, f x ∂volume) := by
  by_cases hab : a ≤ b
  · exact withDensity_ofReal_apply_Ioc_of_le f hf hf_nonneg hab
  · have hba : b ≤ a := le_of_not_ge hab
    -- The interval is empty and the reversed integral is nonpositive.
    rw [Set.Ioc_eq_empty_of_le hba, measure_empty, intervalIntegral.integral_symm b a]
    exact (ENNReal.ofReal_eq_zero.mpr
      (neg_nonpos.mpr (intervalIntegral.integral_nonneg_of_forall hba hf_nonneg))).symm

open Set

/-- The primitive `x ↦ ∫_0^x f(t) dt` attached to a real-valued density `f`. -/
@[expose] noncomputable def densityPrimitive (f : ℝ → ℝ) : ℝ → ℝ :=
  fun x ↦ ∫ t in 0..x, f t ∂volume

/-- The zero-anchored primitive of a continuous nonnegative density is monotone. -/
theorem monotone_densityPrimitive (f : ℝ → ℝ) (hf : Continuous f)
    (hf_nonneg : ∀ x, 0 ≤ f x) :
    Monotone (densityPrimitive f) := by
  intro a b hab
  -- Rewrite the increment of the primitive as the interval integral over `a..b`.
  have hdiff :
      densityPrimitive f b - densityPrimitive f a =
        ∫ x in a..b, f x ∂volume := by
    simpa [densityPrimitive] using
      intervalIntegral.integral_interval_sub_left (f := f) (μ := volume) (a := 0) (b := b) (c := a)
        (hf.intervalIntegrable 0 b) (hf.intervalIntegrable 0 a)
  -- The nonnegative density gives a nonnegative interval integral.
  rw [← sub_nonneg, hdiff]
  exact intervalIntegral.integral_nonneg_of_forall hab hf_nonneg

/-- The Lebesgue–Stieltjes measure of the canonical Stieltjes
function built from the primitive `x ↦ ∫ t in 0..x, f t ∂volume` of a continuous nonnegative
density `f` is the measure with density `f` with respect to Lebesgue measure. -/
theorem stieltjesFunction_densityPrimitive_measure (f : ℝ → ℝ)
    (hf : Continuous f) (hf_nonneg : ∀ x, 0 ≤ f x) :
    ((monotone_densityPrimitive f hf hf_nonneg).stieltjesFunction).measure =
      volume.withDensity (fun x ↦ ENNReal.ofReal (f x)) := by
  let F := densityPrimitive f
  let hFmono : Monotone F := monotone_densityPrimitive f hf hf_nonneg
  have hFcont : Continuous F := by
    change Continuous (fun x : ℝ ↦ ∫ t in 0..x, f t ∂volume)
    exact intervalIntegral.continuous_primitive (μ := volume) (fun a b ↦ hf.intervalIntegrable a b) 0
  have hFcontWithin (x : ℝ) : ContinuousWithinAt F (Ici x) x :=
    hFcont.continuousAt.continuousWithinAt
  refine Measure.ext_of_Ioc _ _ fun a b hab ↦ ?_
  -- Evaluate the Stieltjes interval mass through the actual primitive values.
  rw [StieltjesFunction.measure_Ioc]
  rw [Monotone.stieltjesFunction_eq hFmono, ContinuousWithinAt.rightLim_eq (hFcontWithin b)]
  rw [Monotone.stieltjesFunction_eq hFmono, ContinuousWithinAt.rightLim_eq (hFcontWithin a)]
  have hdiff : F b - F a = ∫ x in a..b, f x ∂volume := by
    simpa [F, densityPrimitive] using
      intervalIntegral.integral_interval_sub_left (f := f) (μ := volume) (a := 0) (b := b) (c := a)
        (hf.intervalIntegrable 0 b) (hf.intervalIntegrable 0 a)
  rw [hdiff]
  exact (withDensity_ofReal_apply_Ioc f hf hf_nonneg a b).symm

end MeasureTheory
