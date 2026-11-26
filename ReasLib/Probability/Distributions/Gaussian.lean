module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import ReasLib.MeasureTheory.Measure.UniformAbsoluteContinuity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

open MeasureTheory

namespace ProbabilityTheory

/-- If a real random variable `X` has Gaussian law with mean `μ` and variance `σ ^ 2`,
then `a * X + b` has Gaussian law with mean `a * μ + b` and variance `(a * σ) ^ 2`. -/
theorem gaussianReal_affine
    {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    {μ σ a b : ℝ}
    (hX : HasLaw X (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    HasLaw (fun ω ↦ a * X ω + b)
      (gaussianReal (a * μ + b) ⟨(a * σ) ^ 2, sq_nonneg (a * σ)⟩) P := by
  -- First transport the law through scaling and then through translation.
  have hAffine := gaussianReal_add_const (gaussianReal_const_mul hX a) b
  -- Normalize the variance parameter.
  have hVariance :
      gaussianReal (a * μ + b) (⟨a ^ 2, sq_nonneg a⟩ * ⟨σ ^ 2, sq_nonneg σ⟩) =
        gaussianReal (a * μ + b) ⟨(a * σ) ^ 2, sq_nonneg (a * σ)⟩ := by
    apply gaussianReal_ext_iff.2
    constructor
    · rfl
    · apply Subtype.ext
      change a ^ 2 * σ ^ 2 = (a * σ) ^ 2
      ring
  exact hVariance ▸ hAffine

/-- At positive variance, the log of the real Gaussian density is a normalization term minus
the squared deviation from the mean divided by twice the variance. -/
lemma log_gaussianPDFReal (x mean variance : ℝ) (hvariance : 0 < variance) :
    let v : NNReal := ⟨variance, le_of_lt hvariance⟩
    Real.log (ProbabilityTheory.gaussianPDFReal mean v x)
      = -(Real.log (2 * Real.pi * variance)) / 2
          + (-(x - mean) ^ 2 / (2 * variance)) := by
  change Real.log (gaussianPDFReal mean ⟨variance, le_of_lt hvariance⟩ x) = _
  -- Expose the Gaussian density and separate the logarithm of the product.
  have hscale : 0 < 2 * Real.pi * variance := by positivity
  rw [gaussianPDFReal_def]
  change Real.log ((Real.sqrt (2 * Real.pi * variance))⁻¹ *
    Real.exp (-(x - mean) ^ 2 / (2 * variance))) = _
  rw [Real.log_mul (inv_ne_zero (Real.sqrt_ne_zero'.mpr hscale))
    (Real.exp_ne_zero _), Real.log_inv, Real.log_exp, Real.log_sqrt hscale.le]
  ring

open Filter MeasureTheory.Measure Set
open scoped ENNReal

/-- Reweighting the standard normal law on `ℝ` by the reciprocal of its Gaussian density
gives Lebesgue measure. -/
theorem standardNormal_withDensity_inv_eq_volume :
    (gaussianReal 0 1).withDensity (fun x ↦ (gaussianPDF 0 1 x)⁻¹) = volume := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero]
  exact withDensity_inv_same (measurable_gaussianPDF 0 1)
    (ae_of_all _ fun x ↦ (gaussianPDF_pos 0 one_ne_zero x).ne')
    (ae_of_all _ fun x ↦ gaussianPDF_ne_top)

/-- The standard normal masses of the closed right tails `[n, ∞)` tend to zero as the
natural threshold `n` tends to infinity. -/
theorem standardNormal_rightTail_tendsto_zero :
    Tendsto (fun n : ℕ ↦ gaussianReal 0 1 (Ici (n : ℝ))) atTop (nhds 0) := by
  have hs : ∀ n : ℕ, NullMeasurableSet (Ici (n : ℝ)) (gaussianReal 0 1) :=
    fun _ ↦ measurableSet_Ici.nullMeasurableSet
  have hmono : Antitone fun n : ℕ ↦ Ici (n : ℝ) :=
    fun _ _ hmn ↦ Ici_subset_Ici.2 (Nat.cast_le.mpr hmn)
  have h_empty : (⋂ n : ℕ, Ici (n : ℝ)) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x
    simpa only [mem_iInter, mem_Ici, not_forall, not_le] using exists_nat_gt x
  simpa only [Function.comp_def, h_empty, measure_empty] using
    tendsto_measure_iInter_atTop hs hmono ⟨0, by simp⟩

/-- Lebesgue measure on `ℝ` fails total continuity with respect to the standard normal law.
Closed right tails have infinite Lebesgue measure even as their standard normal masses tend
to zero. -/
theorem not_totallyContinuous_volume_standardNormal :
    ¬ TotallyContinuous volume (gaussianReal 0 1) := by
  intro htot
  have hvolume : Tendsto (fun n : ℕ ↦ volume (Ici (n : ℝ))) atTop (nhds 0) :=
    htot.tendsto_zero (Eventually.of_forall fun _ ↦ measurableSet_Ici)
      standardNormal_rightTail_tendsto_zero
  have hsmall : ∀ᶠ n : ℕ in atTop, volume (Ici (n : ℝ)) < 1 :=
    hvolume.eventually (Iio_mem_nhds (show (0 : ℝ≥0∞) < 1 by simp))
  obtain ⟨n, hn⟩ := hsmall.exists
  simp [Real.volume_Ici] at hn

/-
Authors: Xuanzhi Ren
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@cdaedff51aa8473d10341ae5afb27386db4d11c1:ReasBook/Books/ProbabilityTheory_Klenke_2020/README.md (formalization contributor).
-/

/-- The centered real Gaussian law with variance `ε` for `ε > 0`. The variance is
clipped at zero for `ε ≤ 0`. -/
@[expose] noncomputable def centeredGaussianReal (ε : ℝ) : Measure ℝ :=
  gaussianReal 0 (Real.toNNReal ε)

/-- The centered real Gaussian law with positive variance assigns zero mass to `{0}`. -/
theorem centeredGaussianReal_apply_singleton_zero {ε : ℝ} (hε : 0 < ε) :
    centeredGaussianReal ε ({0} : Set ℝ) = 0 := by
  have hvariance : Real.toNNReal ε ≠ 0 := (Real.toNNReal_pos.mpr hε).ne'
  exact (nullSingletonClass_gaussianReal (μ := 0) hvariance).measure_singleton 0

/-- For positive radius `δ` and variance `ε`, the centered Gaussian density on
`[x - δ, x + δ]` is bounded below by its value at the endpoint farthest from zero,
at distance `|x| + δ`. -/
private theorem gaussianPDFReal_lowerBound_on_Icc {x δ ε y : ℝ} (hδ : 0 < δ) (hε : 0 < ε)
    (hy : y ∈ Set.Icc (x - δ) (x + δ)) :
    (Real.sqrt (2 * Real.pi * ε))⁻¹ * Real.exp (-((|x| + δ) ^ 2) / (2 * ε)) ≤
      gaussianPDFReal 0 (Real.toNNReal ε) y := by
  -- Proof comment: points in `Icc (x - δ) (x + δ)` satisfy `|y| ≤ |x| + δ`, so the Gaussian
  -- exponent at `y` is bounded below by the exponent at the farthest endpoint.
  have hyAbs : |y| ≤ |x| + δ := by
    have hLower : -(|x| + δ) ≤ y := by
      linarith [hy.1, neg_abs_le x]
    have hUpper : y ≤ |x| + δ := by
      linarith [hy.2, le_abs_self x]
    exact abs_le.2 ⟨hLower, hUpper⟩
  have hySqAbs : |y| ^ 2 ≤ (|x| + δ) ^ 2 := by
    have hRadiusNonneg : 0 ≤ |x| + δ := add_nonneg (abs_nonneg x) hδ.le
    nlinarith [hyAbs, abs_nonneg y, hRadiusNonneg]
  have hySq : y ^ 2 ≤ (|x| + δ) ^ 2 := by
    simpa [sq_abs] using hySqAbs
  rw [gaussianPDFReal_def, Real.coe_toNNReal', max_eq_left hε.le]
  have hExp :
      Real.exp (-((|x| + δ) ^ 2) / (2 * ε)) ≤ Real.exp (-(y ^ 2) / (2 * ε)) := by
    apply Real.exp_le_exp.mpr
    have hDiv : y ^ 2 / (2 * ε) ≤ (|x| + δ) ^ 2 / (2 * ε) := by
      exact div_le_div_of_nonneg_right hySq (by positivity)
    have hNegDiv : -((|x| + δ) ^ 2 / (2 * ε)) ≤ -(y ^ 2 / (2 * ε)) := neg_le_neg hDiv
    simpa [neg_div] using hNegDiv
  have hCoeff : 0 ≤ (Real.sqrt (2 * Real.pi * ε))⁻¹ := by
    positivity
  simpa [sub_zero] using mul_le_mul_of_nonneg_left hExp hCoeff

/-- For positive radius `δ` and variance `ε`, the Gaussian mass of `[x - δ, x + δ]` is
at least its length `2 * δ` times the centered density at distance `|x| + δ` from zero. -/
theorem centeredGaussianReal_Icc_lowerBound {x δ ε : ℝ}
    (hδ : 0 < δ) (hε : 0 < ε) :
    ENNReal.ofReal
      (2 * δ * (Real.sqrt (2 * Real.pi * ε))⁻¹ *
        Real.exp (-((|x| + δ) ^ 2) / (2 * ε))) ≤
      centeredGaussianReal ε (Set.Icc (x - δ) (x + δ)) := by
  -- Compare the Gaussian density with a constant inside the real interval integral.
  have hεnn : Real.toNNReal ε ≠ 0 := (Real.toNNReal_pos.mpr hε).ne'
  have hOrder : x - δ ≤ x + δ := by
    linarith
  rw [centeredGaussianReal, gaussianReal_apply_eq_integral 0 hεnn _]
  apply ENNReal.ofReal_le_ofReal
  have hIntConst :
      IntervalIntegrable
        (fun _ : ℝ ↦
          (Real.sqrt (2 * Real.pi * ε))⁻¹ * Real.exp (-((|x| + δ) ^ 2) / (2 * ε)))
        volume (x - δ) (x + δ) := by
    exact
      (intervalIntegrable_const :
        IntervalIntegrable
          (fun _ : ℝ ↦
            (Real.sqrt (2 * Real.pi * ε))⁻¹ * Real.exp (-((|x| + δ) ^ 2) / (2 * ε)))
          volume (x - δ) (x + δ))
  have hIntPdf :
      IntervalIntegrable (gaussianPDFReal 0 (Real.toNNReal ε)) volume (x - δ) (x + δ) := by
    simpa using (integrable_gaussianPDFReal 0 (Real.toNNReal ε)).intervalIntegrable
  have hIntegral :
      ∫ y in x - δ..x + δ,
          (Real.sqrt (2 * Real.pi * ε))⁻¹ * Real.exp (-((|x| + δ) ^ 2) / (2 * ε))
        ≤ ∫ y in x - δ..x + δ, gaussianPDFReal 0 (Real.toNNReal ε) y := by
    -- Proof comment: monotonicity of interval integrals turns the pointwise density floor into an
    -- interval mass lower bound.
    refine intervalIntegral.integral_mono_on hOrder hIntConst hIntPdf ?_
    intro y hy
    exact gaussianPDFReal_lowerBound_on_Icc hδ hε hy
  calc
    2 * δ * (Real.sqrt (2 * Real.pi * ε))⁻¹ * Real.exp (-((|x| + δ) ^ 2) / (2 * ε))
        = ∫ y in x - δ..x + δ,
            (Real.sqrt (2 * Real.pi * ε))⁻¹ * Real.exp (-((|x| + δ) ^ 2) / (2 * ε)) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
          ring
    _ ≤ ∫ y in x - δ..x + δ, gaussianPDFReal 0 (Real.toNNReal ε) y := hIntegral
    _ = ∫ y in Set.Icc (x - δ) (x + δ), gaussianPDFReal 0 (Real.toNNReal ε) y := by
          rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hOrder]

end ProbabilityTheory
