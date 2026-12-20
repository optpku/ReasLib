/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Distributions.Gaussian.Smoothing
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Characteristic functions and Fourier inversion

The characteristic function of a measure with Lebesgue density on the real
line is the Fourier transform of the complexified density evaluated at
`-t / (2 * π)`. The module gives this identity for almost everywhere finite
extended nonnegative densities and for integrable nonnegative real densities.

For a probability measure, Gaussian damping at positive variance makes the
rescaled characteristic function integrable. Fourier inversion then recovers
the density of the Gaussian-smoothed law from the damped function.
-/

public section

open Filter MeasureTheory
open scoped ENNReal FourierTransform MeasureTheory NNReal ProbabilityTheory Topology

noncomputable section

namespace MeasureTheory

/-- For an almost everywhere measurable and finite Lebesgue density, the characteristic
function of its `withDensity` measure is the Fourier transform of the complexified density
at the normalized frequency. -/
lemma charFun_withDensity_eq_fourier_toReal {f : ℝ → ℝ≥0∞}
    (hf_meas : AEMeasurable f volume) (hf_lt_top : ∀ᵐ x ∂volume, f x < ∞) :
    charFun (volume.withDensity f) =
      fun t : ℝ ↦ 𝓕 (fun x : ℝ ↦ ((f x).toReal : ℂ)) (-(2 * Real.pi)⁻¹ * t) := by
  funext t
  -- Proof comment: rewrite the characteristic function integral against `withDensity`,
  -- then recognize the resulting oscillatory integral as the real Fourier transform.
  rw [MeasureTheory.charFun_apply_real]
  rw [integral_withDensity_eq_integral_toReal_smul₀
    (μ := volume) (f := f) hf_meas hf_lt_top]
  rw [Real.fourier_real_eq_integral_exp_smul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  have hfreq : -2 * Real.pi * x * (-(2 * Real.pi)⁻¹ * t) = t * x := by
    field_simp [Real.pi_ne_zero]
  dsimp only
  rw [hfreq, Complex.ofReal_mul, Complex.real_smul, smul_eq_mul, mul_comm (↑(f x).toReal : ℂ)]

/-- The characteristic function of the Lebesgue measure weighted by an integrable
nonnegative real density is its complexified Fourier transform at the normalized frequency. -/
lemma charFun_withDensity_ofReal_eq_fourier
    {f : ℝ → ℝ} (hf_nonneg : ∀ x, 0 ≤ f x) (hf_int : Integrable f) :
    charFun (volume.withDensity (ENNReal.ofReal ∘ f)) =
      fun t : ℝ ↦ 𝓕 (fun x : ℝ ↦ ((f x : ℝ) : ℂ)) (-(2 * Real.pi)⁻¹ * t) := by
  have hf_aemeas : AEMeasurable (ENNReal.ofReal ∘ f) volume := by
    -- Proof comment: integrable functions are almost everywhere strongly measurable, so applying
    -- `ENNReal.ofReal` preserves the measurability needed for `withDensity`.
    exact hf_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hf_lt_top : ∀ᵐ x ∂volume, (ENNReal.ofReal (f x)) < ∞ := by
    -- Proof comment: every `ENNReal.ofReal` value is finite.
    exact Filter.Eventually.of_forall fun _ ↦ by simp
  -- Proof comment: after rewriting the `withDensity` characteristic function on the ENNReal side,
  -- nonnegativity identifies the `toReal` density with the original real-valued function.
  rw [charFun_withDensity_eq_fourier_toReal (hf_meas := hf_aemeas) (hf_lt_top := hf_lt_top)]
  have htoReal :
      (fun x : ℝ ↦ ((((ENNReal.ofReal ∘ f) x).toReal : ℝ) : ℂ)) =
        fun x : ℝ ↦ ((f x : ℝ) : ℂ) := by
    funext x
    simp [ENNReal.toReal_ofReal (hf_nonneg x)]
  funext t
  simpa using congrArg (fun h : ℝ → ℂ => 𝓕 h (-(2 * Real.pi)⁻¹ * t)) htoReal

end MeasureTheory

namespace ProbabilityTheory

variable (μ : Measure ℝ)

/-- Damping the rescaled characteristic function of a probability measure by a
positive-variance Gaussian makes it Lebesgue integrable. -/
lemma integrable_dampedScaledCharFun [IsProbabilityMeasure μ] {ε : ℝ≥0} (hε : ε ≠ 0) :
    Integrable (fun s : ℝ ↦ charFun μ (-2 * Real.pi * s) *
      Complex.exp (-((2 * Real.pi ^ 2 * (ε : ℝ)) * s ^ 2))) := by
  let g : ℝ → ℂ := fun s ↦ Complex.exp (-((2 * Real.pi ^ 2 * (ε : ℝ)) * s ^ 2))
  have hεposNN : 0 < ε := by
    exact pos_iff_ne_zero.mpr hε
  have hεpos : 0 < (ε : ℝ) := by
    exact_mod_cast hεposNN
  have hg : Integrable g := by
    -- Proof comment: a strictly positive Gaussian exponent gives an `L¹` complex Gaussian.
    have hbreal : 0 < 2 * Real.pi ^ 2 * (ε : ℝ) := by
      positivity
    have hgReal :
        Integrable (fun s : ℝ ↦ Real.exp (-((2 * Real.pi ^ 2 * (ε : ℝ)) * s ^ 2))) := by
      simpa using integrable_exp_neg_mul_sq hbreal
    simpa [g, Complex.ofReal_exp] using
      (hgReal.ofReal :
        Integrable
          (fun s : ℝ ↦
            (((Real.exp (-((2 * Real.pi ^ 2 * (ε : ℝ)) * s ^ 2))) : ℝ) : ℂ))
          volume)
  refine Integrable.mono' hg.norm ?_ ?_
  · -- Proof comment: the damped characteristic function is measurable as a product of measurable
    -- factors.
    fun_prop
  · -- Proof comment: `‖charFun μ‖ ≤ 1`, so the Gaussian factor is a pointwise `L¹` majorant.
    filter_upwards with s
    have hchar_norm : ‖charFun μ (-2 * Real.pi * s)‖ ≤ 1 :=
      norm_charFun_le_one (μ := μ) (-2 * Real.pi * s)
    calc
      ‖charFun μ (-2 * Real.pi * s) * Complex.exp (-((2 * Real.pi ^ 2 * (ε : ℝ)) * s ^ 2))‖
          = ‖charFun μ (-2 * Real.pi * s)‖ * ‖g s‖ := by
              simp [g]
      _ ≤ 1 * ‖g s‖ := by
              exact mul_le_mul_of_nonneg_right hchar_norm (norm_nonneg _)
      _ = ‖g s‖ := by ring

/-- The complexified Gaussian smoothing density of a probability measure at positive
variance is the inverse Fourier transform of its Gaussian-damped rescaled
characteristic function. -/
lemma gaussianSmoothedDensityToComplex_eq_fourierInv_dampedScaledCharFun
    [IsProbabilityMeasure μ] {ε : ℝ≥0} (hε : ε ≠ 0) :
    (fun x : ℝ ↦ ((gaussianSmoothedDensity μ ε x).toReal : ℂ)) =
      𝓕⁻ (fun s : ℝ ↦ charFun μ (-2 * Real.pi * s) *
        Complex.exp (-((2 * Real.pi ^ 2 * (ε : ℝ)) * s ^ 2))) := by
  let f : ℝ → ℂ := fun x ↦ ((gaussianSmoothedDensity μ ε x).toReal : ℂ)
  have hreg := gaussianSmoothedDensityToReal_regular (μ := μ) hε
  have hcont : Continuous f := by
    -- Proof comment: reuse the regularity package already established for each Gaussian
    -- smoothing.
    simpa [f] using hreg.1
  have hint : Integrable f := by
    -- Proof comment: the same regularity package supplies the `L¹` hypothesis for Fourier
    -- inversion.
    simpa [f] using hreg.2
  have hchar :
      charFun (volume.withDensity (gaussianSmoothedDensity μ ε)) =
        fun t : ℝ ↦ 𝓕 f (-(2 * Real.pi)⁻¹ * t) := by
    -- Proof comment: the characteristic function of a `withDensity` measure is exactly the
    -- Fourier transform of the complexified density at the normalized frequency.
    simpa [f] using
      (charFun_withDensity_eq_fourier_toReal (f := gaussianSmoothedDensity μ ε)
        ((measurable_gaussianSmoothedDensity (μ := μ) ε).aemeasurable)
        (Filter.Eventually.of_forall fun x ↦ gaussianSmoothedDensity_lt_top (μ := μ) hε x))
  have hfourier :
      𝓕 f =
        fun s : ℝ ↦ charFun μ (-2 * Real.pi * s) *
          Complex.exp (-((2 * Real.pi ^ 2 * (ε : ℝ)) * s ^ 2)) := by
    ext s
    have hs := congrFun hchar (-2 * Real.pi * s)
    have hsmoothed :=
      congrArg (fun ν : Measure ℝ => charFun ν (-2 * Real.pi * s))
        (gaussianSmoothedLaw_eq_withDensity (μ := μ) hε)
    have hs' :
        charFun (μ ∗ gaussianReal 0 ε) (-2 * Real.pi * s) =
          𝓕 f (-(2 * Real.pi)⁻¹ * (-2 * Real.pi * s)) :=
      hsmoothed.trans hs
    rw [MeasureTheory.charFun_conv, ProbabilityTheory.charFun_gaussianReal] at hs'
    -- Proof comment: evaluating at the normalized frequency `-2πs` turns the Gaussian factor
    -- into the damping term `exp (-(2π²ε)s²)`.
    have harg : -(2 * Real.pi : ℝ)⁻¹ * (-2 * Real.pi * s) = s := by
      field_simp [Real.pi_ne_zero]
    calc
      𝓕 f s = 𝓕 f (-(2 * Real.pi)⁻¹ * (-2 * Real.pi * s)) := by rw [harg]
      _ = charFun μ (-2 * Real.pi * s) *
            Complex.exp
              (↑(-2 * Real.pi * s) * ↑0 * Complex.I - ↑↑ε * ↑(-2 * Real.pi * s) ^ 2 / 2) := by
          exact hs'.symm
      _ = charFun μ (-2 * Real.pi * s) *
            Complex.exp (-((2 * Real.pi ^ 2 * (ε : ℝ)) * s ^ 2)) := by
          have hExpArg :
              (↑(-2 * Real.pi * s) * ↑0 * Complex.I - ↑↑ε * ↑(-2 * Real.pi * s) ^ 2 / 2 : ℂ) =
                -((2 * Real.pi ^ 2 * (ε : ℝ)) * s ^ 2) := by
            norm_num
            ring_nf
          rw [hExpArg]
  have hfourierInt : Integrable (𝓕 f) := by
    -- Proof comment: the previous Gaussian-damping lemma supplies the Fourier-side `L¹`
    -- assumption needed for inversion.
    rw [hfourier]
    exact integrable_dampedScaledCharFun (μ := μ) hε
  -- Proof comment: Fourier inversion now identifies the smoothed density with the inverse
  -- transform of its damped characteristic function.
  calc
    f = 𝓕⁻ (𝓕 f) := by
      symm
      exact Continuous.fourierInv_fourier_eq hcont hint hfourierInt
    _ = 𝓕⁻ (fun s : ℝ ↦ charFun μ (-2 * Real.pi * s) *
        Complex.exp (-((2 * Real.pi ^ 2 * (ε : ℝ)) * s ^ 2))) := by
          rw [hfourier]

end ProbabilityTheory
