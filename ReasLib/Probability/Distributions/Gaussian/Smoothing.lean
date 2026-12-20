/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import ReasLib.Probability.Kernel.Translation
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.Tactic.Positivity

/-!
# Gaussian smoothing of probability measures

Convolving a probability measure on `ℝ` with a centered Gaussian of positive
variance gives a Lebesgue density. At each point, `gaussianSmoothedDensity`
averages the Gaussian density over its center with respect to the original
measure. The resulting density is finite, integrates to one, and is continuous
and integrable when viewed as a complex-valued function.
-/

public section

open Filter MeasureTheory
open scoped ENNReal MeasureTheory NNReal ProbabilityTheory

noncomputable section

namespace ProbabilityTheory

variable (μ : Measure ℝ)

/-- The Gaussian smoothing density is the lower integral of the Gaussian density in its
center against `μ`. For positive variance, it gives the density of `μ ∗ gaussianReal 0 ε`
when `μ` is a probability measure. -/
@[expose] def gaussianSmoothedDensity (μ : Measure ℝ) (ε : ℝ≥0) : ℝ → ℝ≥0∞ :=
  fun x ↦ ∫⁻ y, gaussianPDF y ε x ∂μ

/-- The two-variable Gaussian density kernel is measurable. -/
private lemma measurable_gaussianPDFKernel (ε : ℝ≥0) :
    Measurable (fun z : ℝ × ℝ ↦ gaussianPDF z.1 ε z.2) := by
  exact measurable_uncurry_gaussianPDF.comp
    (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))

/-- For fixed `x`, the Gaussian kernel is measurable in the center
variable. -/
private lemma measurable_gaussianPDF_left (ε : ℝ≥0) (x : ℝ) :
    Measurable (fun y : ℝ ↦ gaussianPDF y ε x) := by
  have hcoords : Measurable (fun y : ℝ ↦ (y, x)) :=
    measurable_id.prodMk measurable_const
  have hcomp := (measurable_gaussianPDFKernel ε).comp hcoords
  simpa only [Function.comp_def, Prod.fst, Prod.snd] using hcomp

/-- For fixed `x`, the real-valued Gaussian kernel is measurable in
the center variable. -/
private lemma measurable_gaussianPDFReal_left (ε : ℝ≥0) (x : ℝ) :
    Measurable (fun y : ℝ ↦ gaussianPDFReal y ε x) := by
  have hcoords : Measurable (fun y : ℝ ↦ (y, ε, x)) :=
    measurable_id.prodMk (measurable_const.prodMk measurable_const)
  exact measurable_uncurry_gaussianPDFReal.comp hcoords

/-- For fixed center `y`, the real-valued Gaussian profile is
continuous in the spatial variable. -/
private lemma continuous_gaussianPDFReal_right (y : ℝ) (ε : ℝ≥0) :
    Continuous (fun x : ℝ ↦ gaussianPDFReal y ε x) := by
  change Continuous
    (fun x : ℝ ↦ (Real.sqrt (2 * Real.pi * ε))⁻¹ * Real.exp (-(x - y) ^ 2 / (2 * ε)))
  exact (Real.continuous_exp.comp
      (((continuous_id.sub continuous_const).pow 2).neg.div_const _)).const_mul _

/-- For an s-finite measure, the Gaussian smoothing density is measurable in the spatial variable. -/
lemma measurable_gaussianSmoothedDensity [SFinite μ] (ε : ℝ≥0) :
    Measurable (gaussianSmoothedDensity μ ε) := by
  -- Proof comment: the Gaussian kernel is jointly measurable, so integrating out the first
  -- variable preserves measurability.
  have hgauss : Measurable (Function.uncurry fun y x ↦ gaussianPDF y ε x) := by
    exact measurable_gaussianPDFKernel ε
  exact Measurable.lintegral_prod_left (μ := μ) (f := fun y x ↦ gaussianPDF y ε x) hgauss

/-- The translated Gaussian convolution kernel is the Gaussian
density kernel over Lebesgue measure. -/
private lemma gaussianTranslationKernel_eq_densityKernel {ε : ℝ≥0} (hε : ε ≠ 0) :
    Kernel.translate (gaussianReal 0 ε) =
      Kernel.withDensity (Kernel.const ℝ (volume : Measure ℝ)) (fun y x ↦ gaussianPDF y ε x) := by
  -- Proof comment: each row of the translation kernel is `δ_y ∗ gaussianReal 0 ε`, which is the
  -- Gaussian law translated by `y` and therefore has density `gaussianPDF y ε`.
  have hgauss : Measurable (Function.uncurry fun y x ↦ gaussianPDF y ε x) := by
    exact measurable_gaussianPDFKernel ε
  ext y s hs
  rw [Kernel.translate_apply,
    Kernel.withDensity_apply' (Kernel.const ℝ (volume : Measure ℝ)) hgauss]
  simp only [Kernel.const_apply]
  have hmap :
      (gaussianReal 0 ε).map (fun z : ℝ ↦ y + z) = gaussianReal y ε := by
    simpa using (ProbabilityTheory.gaussianReal_map_const_add (μ := 0) (v := ε) y)
  rw [Measure.dirac_conv, hmap]
  simpa using gaussianReal_apply y hε s

/-- Convolving a probability measure with a positive-variance centered Gaussian gives the
Lebesgue density obtained by integrating the Gaussian kernel in its center. -/
private lemma gaussianConv_eq_withDensity_integratedKernel [IsProbabilityMeasure μ] {ε : ℝ≥0}
    (hε : ε ≠ 0) :
    μ ∗ gaussianReal 0 ε = volume.withDensity (fun x ↦ ∫⁻ y, gaussianPDF y ε x ∂μ) := by
  have hkernelComp := Kernel.translate_comp_measure μ (gaussianReal 0 ε)
  have hgauss : Measurable (Function.uncurry fun y x ↦ gaussianPDF y ε x) := by
    exact measurable_gaussianPDFKernel ε
  calc
    μ ∗ gaussianReal 0 ε = Kernel.translate (gaussianReal 0 ε) ∘ₘ μ := hkernelComp.symm
    _ =
        (Kernel.withDensity (Kernel.const ℝ (volume : Measure ℝ))
          (fun y x ↦ gaussianPDF y ε x)) ∘ₘ μ := by
          rw [gaussianTranslationKernel_eq_densityKernel (hε := hε)]
    _ = volume.withDensity (fun x ↦ ∫⁻ y, gaussianPDF y ε x ∂μ) := by
          ext s hs
          rw [Measure.bind_apply hs (Kernel.aemeasurable _), withDensity_apply _ hs]
          simp_rw [Kernel.withDensity_apply' _ hgauss]
          let g : ℝ → ℝ → ℝ≥0∞ := fun y x ↦ s.indicator (fun x ↦ gaussianPDF y ε x) x
          have hgMeas : Measurable (Function.uncurry g) := by
            have hpair : Measurable (fun z : ℝ × ℝ ↦ gaussianPDF z.1 ε z.2) := by
              exact measurable_gaussianPDFKernel ε
            convert hpair.indicator (measurable_snd hs) using 1
            funext z
            by_cases hz : z.2 ∈ s <;> simp [g, Function.uncurry, hz]
          -- Proof comment: rewrite both restricted integrals using indicators, then swap the
          -- order of integration once.
          calc
            ∫⁻ y, ∫⁻ x in s, gaussianPDF y ε x ∂volume ∂μ
                = ∫⁻ y, ∫⁻ x, g y x ∂volume ∂μ := by
                    simp_rw [g, ← lintegral_indicator hs]
            _ = ∫⁻ x, ∫⁻ y, g y x ∂μ ∂volume := by
                    rw [lintegral_lintegral_swap hgMeas.aemeasurable]
            _ = ∫⁻ x, s.indicator (fun x ↦ ∫⁻ y, gaussianPDF y ε x ∂μ) x ∂volume := by
                    refine lintegral_congr_ae (Filter.Eventually.of_forall ?_)
                    intro x
                    by_cases hx : x ∈ s
                    · simp [g, hx]
                    · simp [g, hx]
            _ = ∫⁻ x in s, ∫⁻ y, gaussianPDF y ε x ∂μ ∂volume := by
                    rw [lintegral_indicator hs]

/-- Convolving a probability measure with a positive-variance centered Gaussian gives the
Lebesgue measure weighted by its Gaussian smoothing density. -/
lemma gaussianSmoothedLaw_eq_withDensity [IsProbabilityMeasure μ] {ε : ℝ≥0} (hε : ε ≠ 0) :
    μ ∗ gaussianReal 0 ε = volume.withDensity (gaussianSmoothedDensity μ ε) := by
  -- Proof comment: evaluate both measures on measurable sets, rewrite the convolution by Tonelli,
  -- and identify each translated Gaussian slice with its explicit density.
  exact gaussianConv_eq_withDensity_integratedKernel (μ := μ) hε

/-- The Gaussian smoothing density of a probability measure at positive variance has
Lebesgue integral one. -/
lemma lintegral_gaussianSmoothedDensity_eq_one [IsProbabilityMeasure μ] {ε : ℝ≥0}
    (hε : ε ≠ 0) :
    ∫⁻ x, gaussianSmoothedDensity μ ε x ∂volume = 1 := by
  -- Proof comment: the smoothed law is still a probability measure, and the preceding density
  -- description turns its total mass into the Lebesgue integral of the smoothed density.
  have hUniv :=
    congrArg
      (fun ν : Measure ℝ => ν Set.univ)
      (gaussianSmoothedLaw_eq_withDensity (μ := μ) hε)
  simpa [withDensity_apply] using hUniv.symm

/-- A Gaussian density with nonzero variance never exceeds its peak value
`(√(2 * π * ε))⁻¹`. -/
lemma gaussianPDFReal_le_peak {ε : ℝ≥0} (hε : ε ≠ 0) (x y : ℝ) :
    gaussianPDFReal y ε x ≤ (Real.sqrt (2 * Real.pi * ε))⁻¹ := by
  -- Proof comment: the exponential factor in the Gaussian kernel is at most `1` because its
  -- exponent is nonpositive.
  rw [gaussianPDFReal]
  have hexp : Real.exp (-(x - y) ^ 2 / (2 * (ε : ℝ))) ≤ 1 := by
    -- Proof comment: the quadratic term is nonnegative and the Gaussian variance is positive.
    refine Real.exp_le_one_iff.mpr ?_
    exact div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (sq_nonneg (x - y)))
      (by positivity : 0 ≤ (2 : ℝ) * ε)
  have hcoef : 0 ≤ (Real.sqrt (2 * Real.pi * ε))⁻¹ := by
    positivity
  -- Proof comment: multiplying by the nonnegative prefactor preserves the bound.
  simpa [mul_comm, mul_left_comm, mul_assoc] using mul_le_mul_of_nonneg_left hexp hcoef

/-- The Gaussian smoothing density of a probability measure at positive variance is finite
at every point. -/
lemma gaussianSmoothedDensity_lt_top [IsProbabilityMeasure μ] {ε : ℝ≥0} (hε : ε ≠ 0)
    (x : ℝ) :
    gaussianSmoothedDensity μ ε x < ∞ := by
  -- Proof comment: dominate the kernel by the Gaussian peak and use that `μ` has total mass `1`.
  have hbound :
      gaussianSmoothedDensity μ ε x ≤ ENNReal.ofReal ((Real.sqrt (2 * Real.pi * ε))⁻¹) := by
    calc
      gaussianSmoothedDensity μ ε x = ∫⁻ y, gaussianPDF y ε x ∂μ := rfl
      _ ≤ ∫⁻ y, ENNReal.ofReal ((Real.sqrt (2 * Real.pi * ε))⁻¹) ∂μ := by
        refine lintegral_mono fun y ↦ ?_
        -- Proof comment: apply the pointwise peak bound inside the nonnegative integral.
        exact ENNReal.ofReal_le_ofReal (gaussianPDFReal_le_peak (hε := hε) x y)
      _ = ENNReal.ofReal ((Real.sqrt (2 * Real.pi * ε))⁻¹) * μ Set.univ := by
        rw [lintegral_const]
      _ = ENNReal.ofReal ((Real.sqrt (2 * Real.pi * ε))⁻¹) := by
        simp [measure_univ]
  -- Proof comment: the dominating constant is a finite `ENNReal`, so the smoothed density is too.
  exact lt_of_le_of_lt hbound <| by
    simpa using
      (ENNReal.ofReal_lt_top : ENNReal.ofReal ((Real.sqrt (2 * Real.pi * ε))⁻¹) < ∞)

/-- The real-valued Gaussian smoothing density of a probability measure at positive variance
is Lebesgue integrable. -/
lemma integrable_gaussianSmoothedDensityToReal [IsProbabilityMeasure μ] {ε : ℝ≥0} (hε : ε ≠ 0) :
    Integrable (fun x ↦ (gaussianSmoothedDensity μ ε x).toReal) := by
  -- Proof comment: the smoothed density has total mass `1`, so its `toReal` version lies in `L¹`.
  have hfinite : ∫⁻ x, gaussianSmoothedDensity μ ε x ∂volume ≠ ∞ := by
    rw [lintegral_gaussianSmoothedDensity_eq_one (μ := μ) hε]
    simp
  exact integrable_toReal_of_lintegral_ne_top
    ((measurable_gaussianSmoothedDensity (μ := μ) ε).aemeasurable) hfinite

/-- The complexification of the real-valued Gaussian smoothing density of a probability
measure at positive variance is continuous and Lebesgue integrable. -/
lemma gaussianSmoothedDensityToReal_regular [IsProbabilityMeasure μ] {ε : ℝ≥0} (hε : ε ≠ 0) :
    Continuous (fun x ↦ ((gaussianSmoothedDensity μ ε x).toReal : ℂ)) ∧
      Integrable (fun x ↦ ((gaussianSmoothedDensity μ ε x).toReal : ℂ)) := by
  -- Proof comment: rewrite the smoothed density as an integral of the continuous Gaussian kernel
  -- against the probability measure `μ`, and then apply dominated convergence in the parameter.
  have hrepr :
      (fun x ↦ (gaussianSmoothedDensity μ ε x).toReal) = fun x ↦ ∫ y, gaussianPDFReal y ε x ∂μ := by
    ext x
    have hmeas : AEMeasurable (fun y ↦ gaussianPDF y ε x) μ := by
      -- Proof comment: the Gaussian kernel is measurable in the integration variable.
      exact (measurable_gaussianPDF_left ε x).aemeasurable
    have htop : ∀ᵐ y ∂μ, gaussianPDF y ε x < ∞ := by
      -- Proof comment: every Gaussian kernel value is a finite `ENNReal`.
      exact Filter.Eventually.of_forall fun _ ↦ gaussianPDF_lt_top
    calc
      (gaussianSmoothedDensity μ ε x).toReal = ∫ y, (gaussianPDF y ε x).toReal ∂μ := by
        rw [gaussianSmoothedDensity, MeasureTheory.integral_toReal hmeas htop]
      _ = ∫ y, gaussianPDFReal y ε x ∂μ := by
        congr with y
        rw [toReal_gaussianPDF]
  have hcontReal : Continuous (fun x ↦ (gaussianSmoothedDensity μ ε x).toReal) := by
    rw [hrepr]
    apply MeasureTheory.continuous_of_dominated
    · intro x
      -- Proof comment: each Gaussian slice is measurable as a function of the integration
      -- variable.
      exact (measurable_gaussianPDFReal_left ε x).aestronglyMeasurable
    · intro x
      -- Proof comment: the peak bound gives a single integrable dominator, independent of `x`.
      exact Filter.Eventually.of_forall fun y ↦ by
        calc
          ‖gaussianPDFReal y ε x‖ = gaussianPDFReal y ε x := by
            rw [Real.norm_of_nonneg (gaussianPDFReal_nonneg y ε x)]
          _ ≤ (Real.sqrt (2 * Real.pi * ε))⁻¹ := gaussianPDFReal_le_peak (hε := hε) x y
    · exact integrable_const ((Real.sqrt (2 * Real.pi * ε))⁻¹)
    · -- Proof comment: for each fixed center `y`, the Gaussian profile is continuous in `x`.
      exact Filter.Eventually.of_forall fun y ↦ by
        exact continuous_gaussianPDFReal_right y ε
  have hIntComplex :
      Integrable (fun x ↦ ((gaussianSmoothedDensity μ ε x).toReal : ℂ)) := by
    -- Proof comment: the complex-valued version is just the `Complex.ofReal` image of the real
    -- `L¹` density.
    exact (integrable_gaussianSmoothedDensityToReal (μ := μ) hε).ofReal
  refine ⟨?_, hIntComplex⟩
  -- Proof comment: continuity survives the final coercion from `ℝ` to `ℂ`.
  exact Complex.continuous_ofReal.comp hcontReal

end ProbabilityTheory
