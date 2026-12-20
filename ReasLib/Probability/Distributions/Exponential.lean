/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.HasLaw
public import ReasLib.Probability.SampleExtrema
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.FieldSimp

public import Mathlib.Probability.Moments.Variance
public import ReasLib.MeasureTheory.Measure.Measurability

/-!
# Exponential distributions

For a positive rate `θ`, the exponential law has survival function
`exp (-θ * t)` for `t ≥ 0`, mean `1 / θ`, and variance `1 / θ^2`.
Scaling the variable by a positive factor divides its rate by that factor.
Among almost surely strictly positive random variables, the multiplicative
survival identity characterizes exponential laws.

For two independent exponential variables, the probability that the first is
smaller is its rate divided by the sum of the rates. For a finite nonempty
independent family, the minimum has exponential law with the summed rate,
and the CDF of the maximum is the product of the marginal CDFs.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapters 1, 2, 5, and 8.
-/

public section

open MeasureTheory Set

namespace ProbabilityTheory

/-- For a positive rate `θ` and a positive scalar `a`, pushing the exponential measure of
rate `θ` forward along `x ↦ a * x` gives the exponential measure of rate `θ / a`. -/
theorem expMeasure_map_const_mul
    {θ a : ℝ} (hθ : 0 < θ) (ha : 0 < a) :
    (expMeasure θ).map (fun x : ℝ ↦ a * x) = expMeasure (θ / a) := by
  have hθ_div_a := div_pos hθ ha
  have hScale : Measurable (fun x : ℝ ↦ a * x) := by fun_prop
  have hProb := isProbabilityMeasure_expMeasure hθ
  have hMapProb := @Measure.isProbabilityMeasure_map _ _ _ _ _ hProb _ hScale.aemeasurable
  have hScaledProb := isProbabilityMeasure_expMeasure hθ_div_a
  refine @Measure.eq_of_cdf _ _ hMapProb hScaledProb (StieltjesFunction.ext fun x ↦ ?_)
  -- Rewrite the pushed-forward CDF through the preimage of the interval `Iic x`.
  have hMapCdf :
      cdf ((expMeasure θ).map (fun x : ℝ ↦ a * x)) x =
        cdf (expMeasure θ) (x / a) := by
    rw [@cdf_eq_real _ hMapProb x, map_measureReal_apply hScale measurableSet_Iic,
      preimage_const_mul_Iic₀ x ha, ← @cdf_eq_real _ hProb (x / a)]
  rw [hMapCdf, cdf_expMeasure_eq hθ, cdf_expMeasure_eq hθ_div_a]
  have hNonneg : 0 ≤ x / a ↔ 0 ≤ x := by
    rw [div_nonneg_iff]
    simp [ha.le, not_le.mpr ha]
  -- The sign tests agree, and the exponential terms have the same exponent.
  simp only [hNonneg, div_mul_eq_mul_div₀, mul_div_assoc]

/-- Multiplying a real random variable with exponential law of positive rate `θ` by a
positive scalar `a` gives a random variable with exponential law of rate `θ / a`. -/
theorem expMeasure_const_mul
    {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    {θ a : ℝ}
    (hX : HasLaw X (expMeasure θ) P)
    (hθ : 0 < θ) (ha : 0 < a) :
    HasLaw (fun ω ↦ a * X ω) (expMeasure (θ / a)) P := by
  -- Compose the original law with the positive scaling map and identify the pushforward.
  exact HasLaw.comp ⟨by fun_prop, expMeasure_map_const_mul hθ ha⟩ hX

/-- The mean of the exponential measure of positive rate `θ` is `1 / θ`. -/
theorem integral_id_expMeasure {θ : ℝ} (hθ : 0 < θ) :
    (∫ x, x ∂expMeasure θ) = 1 / θ := by
  rw [expMeasure, gammaMeasure,
    integral_withDensity_eq_integral_toReal_smul (μ := volume) (f := gammaPDF 1 θ)
      (measurable_gammaPDFReal 1 θ).ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have hIndicator :
      (fun x : ℝ ↦ (gammaPDF 1 θ x).toReal • x) =
        indicator (Ici 0) (fun x ↦ θ * (x ^ ((2 : ℝ) - 1) * Real.exp (-(θ * x)))) := by
    funext x
    rw [gammaPDF, ENNReal.toReal_ofReal (gammaPDFReal_nonneg zero_lt_one hθ x), smul_eq_mul]
    by_cases hx : 0 ≤ x
    · simp [gammaPDFReal, hx, show (2 : ℝ) - 1 = 1 by norm_num,
        mul_comm, mul_left_comm]
    · simp [gammaPDFReal, hx]
  have hGamma : Real.Gamma 2 = 1 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one,
      mul_one]
  rw [hIndicator, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi,
    integral_const_mul,
    Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (r := θ) (by norm_num) hθ,
    hGamma, mul_one, Real.rpow_two]
  field_simp [hθ.ne']

/-- The identity function is integrable under the exponential measure of positive rate `θ`. -/
theorem integrable_id_expMeasure {θ : ℝ} (hθ : 0 < θ) :
    Integrable (fun x : ℝ ↦ x) (expMeasure θ) := by
  exact Integrable.of_integral_ne_zero
    ((integral_id_expMeasure hθ).trans_ne (one_div_ne_zero hθ.ne'))

open Filter
open scoped ENNReal ProbabilityTheory Topology

universe u

section

variable {Ω : Type u} [MeasurableSpace Ω]
variable {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}

/-- The strict upper tail of the exponential measure with positive rate `θ` at a
nonnegative threshold `t` is `ENNReal.ofReal (Real.exp (-(θ * t)))`. -/
theorem expMeasure_Ioi_eq_exp_of_nonneg {θ t : ℝ} (hθ : 0 < θ) (ht : 0 ≤ t) :
    expMeasure θ (Ioi t) = ENNReal.ofReal (Real.exp (-(θ * t))) := by
  -- compute the tail as the complement of the cdf on `Iic t`.
  have hExpProb := isProbabilityMeasure_expMeasure hθ
  have hIic :
      (expMeasure θ).real (Iic t) = 1 - Real.exp (-(θ * t)) := by
    rw [← @cdf_eq_real (expMeasure θ) hExpProb t, cdf_expMeasure_eq hθ t, ite_eq_left ht]
  have hTailReal :
      (expMeasure θ).real (Ioi t) = Real.exp (-(θ * t)) := by
    calc
      (expMeasure θ).real (Ioi t) = 1 - (expMeasure θ).real (Iic t) := by
        simpa using
          (@probReal_compl_eq_one_sub ℝ _ (expMeasure θ) (Iic t) hExpProb measurableSet_Iic)
      _ = Real.exp (-(θ * t)) := by rw [hIic]; ring
  calc
    expMeasure θ (Ioi t) = ENNReal.ofReal ((expMeasure θ).real (Ioi t)) := by
      symm
      apply MeasureTheory.ofReal_measureReal
      exact ne_top_of_le_ne_top (hExpProb.measure_univ ▸ ENNReal.one_ne_top)
        (measure_mono (subset_univ _))
    _ = ENNReal.ofReal (Real.exp (-(θ * t))) := by rw [hTailReal]

/-- The exponential measure is zero when its rate is nonpositive. -/
lemma expMeasure_eq_zero_of_nonpos {θ : ℝ} (hθ : θ ≤ 0) : expMeasure θ = 0 := by
  -- Proof comment: rewrite the exponential law as a `withDensity` measure and show the density
  -- vanishes pointwise because it is zero on `(-∞, 0)` and nonpositive on `[0, ∞)`.
  rw [expMeasure, gammaMeasure]
  have hzero : gammaPDF 1 θ =ᵐ[volume] 0 := by
    filter_upwards with x
    by_cases hx : 0 ≤ x
    · rw [show gammaPDF 1 θ x = exponentialPDF θ x by rfl, exponentialPDF_of_nonneg hx]
      apply ENNReal.ofReal_eq_zero.2
      exact mul_nonpos_of_nonpos_of_nonneg hθ (le_of_lt (Real.exp_pos _))
    · exact exponentialPDF_of_neg (lt_of_not_ge hx)
  rw [withDensity_congr_ae hzero, withDensity_zero]

/-- A random variable on a probability space with exponential law of rate `θ`
has positive rate. -/
theorem HasLaw.expMeasure_rate_pos {X : Ω → ℝ} {θ : ℝ}
    (hX : HasLaw X (expMeasure θ) P) : 0 < θ := by
  by_contra! hθ
  have hProb := hX.isProbabilityMeasure_iff.mp (inferInstance : IsProbabilityMeasure P)
  have hUniv := hProb.measure_univ
  rw [expMeasure_eq_zero_of_nonpos hθ] at hUniv
  simp at hUniv

omit [IsProbabilityMeasure P] in
/-- A random variable with exponential law is almost surely nonnegative. -/
theorem HasLaw.ae_nonneg_of_expMeasure {X : Ω → ℝ} {θ : ℝ} (hX : HasLaw X (expMeasure θ) P) :
    ∀ᵐ ω ∂P, 0 ≤ X ω := by
  -- Proof comment: the exponential density vanishes on `Iio 0`, so the pushforward law gives
  -- zero mass to the negative half-line and `HasLaw.ae_iff` transports the support statement back.
  have hIio : expMeasure θ (Set.Iio 0) = 0 := by
    rw [expMeasure, gammaMeasure, withDensity_apply _ measurableSet_Iio]
    change ∫⁻ x in Iio 0, exponentialPDF θ x = 0
    exact lintegral_exponentialPDF_of_nonpos (x := 0) le_rfl
  have hAe : ∀ᵐ x ∂expMeasure θ, 0 ≤ x := by
    rw [ae_iff]
    simpa only [not_le, ← Set.Iio_def] using hIio
  have hp : Measurable fun x : ℝ ↦ 0 ≤ x := by fun_prop
  exact (hX.ae_iff (p := fun x : ℝ ↦ 0 ≤ x) hp).2 hAe

/-- For positive rate `θ`, the integral of a real function against the exponential
measure is its Lebesgue integral weighted by the exponential density. -/
theorem integral_expMeasure_eq_integral_density {θ : ℝ} (hθ : 0 < θ) {f : ℝ → ℝ} :
    ∫ x, f x ∂expMeasure θ = ∫ x, exponentialPDFReal θ x * f x := by
  -- Proof comment: unfold `expMeasure` as a `withDensity` measure and simplify the scalar density.
  rw [expMeasure, gammaMeasure,
    integral_withDensity_eq_integral_toReal_smul (μ := volume) (f := gammaPDF 1 θ)
      (measurable_gammaPDFReal 1 θ).ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae ?_
  filter_upwards with x
  rw [gammaPDF, ENNReal.toReal_ofReal (gammaPDFReal_nonneg zero_lt_one hθ x), smul_eq_mul]
  rfl

/-- A random variable on a probability space with exponential law is integrable. -/
theorem HasLaw.integrable_of_expMeasure {X : Ω → ℝ} {θ : ℝ}
    (hX : HasLaw X (expMeasure θ) P) : Integrable X P := by
  have hId : Integrable (fun x : ℝ ↦ x) (P.map X) := by
    rw [hX.map_eq]
    exact integrable_id_expMeasure hX.expMeasure_rate_pos
  exact (integrable_map_measure aestronglyMeasurable_id hX.aemeasurable).1 hId

/-- The pointwise minimum of two random variables with the same exponential law
on a probability space is integrable. -/
theorem integrable_min_of_hasLaw_expMeasure {X₁ X₂ : Ω → ℝ} {θ : ℝ}
    (hX₁ : HasLaw X₁ (expMeasure θ) P) (hX₂ : HasLaw X₂ (expMeasure θ) P) :
    Integrable (fun ω ↦ X₁ ω ⊓ X₂ ω) P :=
  hX₁.integrable_of_expMeasure.inf hX₂.integrable_of_expMeasure

/-- For positive rate `θ` and nonnegative cutoff `x`, the first moment of the exponential
density on `[0, x]` is `1 / θ - (x + 1 / θ) * exp (-(θ * x))`. -/
theorem intervalIntegral_expDensity_mul_id {θ x : ℝ} (hθ : 0 < θ) (hx : 0 ≤ x) :
    ∫ y in 0..x, (θ * Real.exp (-(θ * y))) * y =
      1 / θ - (x + 1 / θ) * Real.exp (-(θ * x)) := by
  -- Proof comment: evaluate the interval integral by the fundamental theorem of calculus with the
  -- antiderivative `y ↦ -(y + 1 / θ) * exp (-(θ * y))`.
  let F : ℝ → ℝ := fun y ↦ -(y + 1 / θ) * Real.exp (-(θ * y))
  have hFderiv : ∀ y ∈ Set.Ioo 0 x, HasDerivAt F ((θ * Real.exp (-(θ * y))) * y) y := by
    intro y _
    dsimp [F]
    have hLeft : HasDerivAt (fun t : ℝ ↦ -(t + 1 / θ)) (-1) y := by
      exact ((hasDerivAt_id y).add_const (1 / θ)).neg
    have hRight : HasDerivAt (fun t : ℝ ↦ Real.exp (-(θ * t)))
        (-(θ * Real.exp (-(θ * y)))) y := by
      have hNeg := (hasDerivAt_neg_exp_mul_exp (r := θ) (x := y)).neg
      change HasDerivAt (fun t : ℝ ↦ -(-Real.exp (-(θ * t))))
        (-(θ * Real.exp (-(θ * y)))) y at hNeg
      simpa only [neg_neg] using hNeg
    have hDerivative :
        -1 * Real.exp (-(θ * y)) + -(y + 1 / θ) * -(θ * Real.exp (-(θ * y))) =
          (θ * Real.exp (-(θ * y))) * y := by
      field_simp [hθ.ne']
      ring
    rw [← hDerivative]
    exact hLeft.mul hRight
  have hFcont : ContinuousOn F (Set.Icc 0 x) := by
    -- Proof comment: the antiderivative is built from continuous algebraic and exponential pieces.
    refine Continuous.continuousOn ?_
    continuity
  have hInt : IntervalIntegrable (fun y ↦ (θ * Real.exp (-(θ * y))) * y) volume 0 x := by
    -- Proof comment: continuity on the closed interval gives interval integrability directly.
    refine ContinuousOn.intervalIntegrable_of_Icc hx ?_
    refine Continuous.continuousOn ?_
    continuity
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx hFcont hFderiv hInt]
  simp [F]
  field_simp [hθ.ne']
  ring

/-- For positive rate `θ` and nonnegative cap `x`, the expectation of the minimum of
`x` and an exponential variable of rate `θ` is `(1 - exp (-(θ * x))) / θ`. -/
theorem integral_min_expMeasure_of_nonneg {θ x : ℝ} (hθ : 0 < θ) (hx : 0 ≤ x) :
    ∫ y, x ⊓ y ∂expMeasure θ = (1 - Real.exp (-(θ * x))) / θ := by
  -- Split the expectation at the cap into a truncated first moment and a tail term.
  have hAeNonneg : ∀ᵐ y ∂expMeasure θ, 0 ≤ y :=
    (HasLaw.id (μ := expMeasure θ)).ae_nonneg_of_expMeasure
  have hMinInt : Integrable (fun y : ℝ ↦ x ⊓ y) (expMeasure θ) := by
    -- Proof comment: on the almost-sure support `{y | 0 ≤ y}`, the minimum is nonnegative and
    -- bounded above by `y`, so the known first moment controls the whole integrand.
    refine (integrable_id_expMeasure hθ).mono'
      ((stronglyMeasurable_const.inf stronglyMeasurable_id).aestronglyMeasurable) ?_
    filter_upwards [hAeNonneg] with y hy
    have hMinNonneg : 0 ≤ x ⊓ y := le_inf hx hy
    rw [Real.norm_of_nonneg hMinNonneg]
    exact inf_le_right
  have hLeft :
      ∫ y in Set.Iic x, x ⊓ y ∂expMeasure θ =
        ∫ y in 0..x, (θ * Real.exp (-(θ * y))) * y := by
    -- Proof comment: on `Iic x`, the minimum collapses to `y`; rewriting the set integral through
    -- the exponential density leaves exactly the finite interval `[0, x]`.
    calc
      ∫ y in Set.Iic x, x ⊓ y ∂expMeasure θ = ∫ y in Set.Iic x, y ∂expMeasure θ := by
        refine setIntegral_congr_fun measurableSet_Iic (fun y hy ↦ ?_)
        exact min_eq_right hy
      _ = ∫ y in 0..x, (θ * Real.exp (-(θ * y))) * y := by
        rw [← integral_indicator measurableSet_Iic, integral_expMeasure_eq_integral_density hθ]
        have hIndicator :
            (fun y ↦
              exponentialPDFReal θ y * Set.indicator (Set.Iic x) (fun z ↦ z) y) =
              Set.indicator (Set.Icc 0 x) (fun y ↦ (θ * Real.exp (-(θ * y))) * y) := by
          funext y
          by_cases hyx : y ≤ x <;> by_cases hy0 : 0 ≤ y <;>
            simp [Set.indicator, hyx, hy0, exponentialPDFReal, gammaPDFReal]
        rw [hIndicator, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le hx]
  have hRight :
      ∫ y in Set.Ioi x, x ⊓ y ∂expMeasure θ = x * Real.exp (-(θ * x)) := by
    have hIoi : (expMeasure θ).real (Set.Ioi x) = Real.exp (-(θ * x)) := by
      rw [Measure.real_def, expMeasure_Ioi_eq_exp_of_nonneg hθ hx,
        ENNReal.toReal_ofReal (Real.exp_pos _).le]
    calc
      ∫ y in Set.Ioi x, x ⊓ y ∂expMeasure θ = ∫ y in Set.Ioi x, x ∂expMeasure θ := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro y hy
        exact min_eq_left (le_of_lt hy)
      _ = (expMeasure θ).real (Set.Ioi x) * x := by
        rw [MeasureTheory.setIntegral_const]
        simp [smul_eq_mul, mul_comm]
      _ = x * Real.exp (-(θ * x)) := by
        rw [hIoi]
        ring
  calc
    ∫ y, x ⊓ y ∂expMeasure θ
        = ∫ y in Set.Iic x, x ⊓ y ∂expMeasure θ
            + ∫ y in Set.Ioi x, x ⊓ y ∂expMeasure θ := by
            symm
            simpa [Set.compl_Iic] using
              (integral_add_compl (μ := expMeasure θ) (f := fun y : ℝ ↦ x ⊓ y)
                measurableSet_Iic hMinInt)
    _ = (∫ y in 0..x, (θ * Real.exp (-(θ * y))) * y) + x * Real.exp (-(θ * x)) := by
          rw [hLeft, hRight]
    _ = (1 / θ - (x + 1 / θ) * Real.exp (-(θ * x))) + x * Real.exp (-(θ * x)) := by
          rw [intervalIntegral_expDensity_mul_id (θ := θ) (x := x) hθ hx]
    _ = (1 - Real.exp (-(θ * x))) / θ := by
          field_simp [hθ.ne']
          ring

/-- A nonnegative tail identity determines the whole pushforward law
by comparing cdfs on the positive and negative half-lines. -/
private lemma hasLaw_expMeasure_of_tail_eq_on_nonneg
    {θ : ℝ} (hθ : 0 < θ) (hX_meas : Measurable X) (hX_pos : ∀ᵐ ω ∂P, 0 < X ω)
    (hTailEq : ∀ t : ℝ, 0 ≤ t → P (X ⁻¹' Ioi t) = expMeasure θ (Ioi t)) :
    HasLaw X (expMeasure θ) P := by
  -- Recover the pushforward distribution from its cdf.
  refine ⟨hX_meas.aemeasurable, ?_⟩
  let μ : Measure ℝ := Measure.map X P
  have hMapProb : IsProbabilityMeasure μ :=
    MeasureTheory.Measure.isProbabilityMeasure_map hX_meas.aemeasurable
  have hExpProb := isProbabilityMeasure_expMeasure hθ
  have hIoi_zero_one : P (X ⁻¹' Ioi (0 : ℝ)) = 1 := by
    exact (mem_ae_iff_prob_eq_one (μ := P) (hX_meas measurableSet_Ioi)).1 hX_pos
  have hCdfEq : cdf μ = cdf (expMeasure θ) := by
    ext x
    by_cases hx : 0 ≤ x
    · -- Proof comment: on `x ≥ 0`, the assumed tail formula determines the cdf directly.
      have hTailReal : μ.real (Ioi x) = Real.exp (-(θ * x)) := by
        calc
          μ.real (Ioi x) = (μ (Ioi x)).toReal := by rw [MeasureTheory.Measure.real_def]
          _ = (expMeasure θ (Ioi x)).toReal := by
            rw [show μ (Ioi x) = P (X ⁻¹' Ioi x) by
              rw [MeasureTheory.Measure.map_apply hX_meas measurableSet_Ioi]]
            rw [hTailEq x hx]
          _ = Real.exp (-(θ * x)) := by
            rw [expMeasure_Ioi_eq_exp_of_nonneg hθ hx, ENNReal.toReal_ofReal]
            positivity
      have hComp : μ.real (Ioi x) = 1 - μ.real (Iic x) := by
        simpa using
          (@probReal_compl_eq_one_sub ℝ _ μ (Iic x) hMapProb measurableSet_Iic)
      have hIicReal : μ.real (Iic x) = 1 - Real.exp (-(θ * x)) := by
        linarith
      calc
        (cdf μ) x = μ.real (Iic x) := by rw [@cdf_eq_real μ hMapProb]
        _ = 1 - Real.exp (-(θ * x)) := hIicReal
        _ = (cdf (expMeasure θ)) x := by
          rw [cdf_expMeasure_eq hθ x, ite_eq_left hx]
    · -- Proof comment: on `x < 0`, strict positivity of `X` forces the cdf to vanish.
      have hx' : x < 0 := lt_of_not_ge hx
      have hIic_zero_zero : μ (Iic (0 : ℝ)) = 0 := by
        have hTailZero : μ (Ioi (0 : ℝ)) = 1 := by
          rw [show μ (Ioi (0 : ℝ)) = P (X ⁻¹' Ioi (0 : ℝ)) by
            rw [MeasureTheory.Measure.map_apply hX_meas measurableSet_Ioi]]
          exact hIoi_zero_one
        simpa using
          (@prob_compl_eq_zero_iff ℝ _ μ (Ioi 0) hMapProb measurableSet_Ioi).2 hTailZero
      have hIic_zero : μ (Iic x) = 0 := by
        refine MeasureTheory.measure_mono_null (μ := μ) ?_ hIic_zero_zero
        intro y hy
        exact le_trans hy hx'.le
      calc
        (cdf μ) x = μ.real (Iic x) := by rw [@cdf_eq_real μ hMapProb]
        _ = 0 := by rw [MeasureTheory.Measure.real_def, hIic_zero, ENNReal.toReal_zero]
        _ = (cdf (expMeasure θ)) x := by
          rw [cdf_expMeasure_eq hθ x, ite_eq_right hx]
  have hMapEq : μ = expMeasure θ :=
    (@Measure.cdf_eq_iff μ (expMeasure θ) hMapProb hExpProb).1 hCdfEq
  simpa [μ] using hMapEq

/-- A multiplicative survival function on `ℝ≥0` is strictly positive
everywhere once one positive tail value is known. -/
private lemma survivalFunctionPos_of_memoryless {S : ℝ → ℝ}
    (hZero : S 0 = 1)
    (hNonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ S t)
    (hAnti : AntitoneOn S (Set.Ici 0))
    (hMul : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → S (s + t) = S s * S t)
    (hSmall : ∃ u > 0, 0 < S u) :
    ∀ t : ℝ, 0 ≤ t → 0 < S t := by
  intro t ht
  rcases hSmall with ⟨u, hu, hSu⟩
  by_cases ht0 : t = 0
  · -- Proof comment: the origin is normalized by `S 0 = 1`.
    subst ht0
    simp [hZero]
  · -- Proof comment: subdivide `t` into many smaller pieces and compare one piece with `u`.
    by_contra hSt
    have hSt' : S t = 0 := by
      have hSt_nonneg : 0 ≤ S t := hNonneg t ht
      linarith
    obtain ⟨n, hn_gt⟩ : ∃ n : ℕ, t / u < n := exists_nat_gt (t / u)
    have hn_ne_zero : n ≠ 0 := by
      intro hn0
      subst hn0
      have : 0 < t / u := by positivity
      linarith
    have hn_nat : 0 < n := Nat.pos_of_ne_zero hn_ne_zero
    have hn : 0 < (n : ℝ) := by exact_mod_cast hn_nat
    let a : ℝ := t / n
    have ha_nonneg : 0 ≤ a := by
      dsimp [a]
      positivity
    have ha_le_u : a ≤ u := by
      have htu : t < (n : ℝ) * u := by
        exact (div_lt_iff₀ hu).mp hn_gt
      exact (div_le_iff₀ hn).2 <| by simpa [mul_comm] using htu.le
    have hPow :
        ∀ m : ℕ, S ((m : ℝ) * a) = (S a) ^ m := by
      intro m
      induction m with
      | zero =>
          simp [hZero]
      | succ m hm =>
          have hSucc : ((Nat.succ m : ℝ) * a) = (m : ℝ) * a + a := by
            norm_num [Nat.succ_eq_add_one, add_mul]
          calc
            S ((Nat.succ m : ℝ) * a) = S ((m : ℝ) * a + a) := by rw [hSucc]
            _ = S ((m : ℝ) * a) * S a := by
              rw [hMul ((m : ℝ) * a) a (by positivity) ha_nonneg]
            _ = (S a) ^ m * S a := by rw [hm]
            _ = (S a) ^ Nat.succ m := by rw [pow_succ, mul_comm]
    have ht_eq : t = (n : ℝ) * a := by
      dsimp [a]
      field_simp [hn_ne_zero]
    have hSa_zero : S a = 0 := by
      have hPowZero : (S a) ^ n = 0 := by
        rw [← hPow n, ← ht_eq, hSt']
      exact eq_zero_of_pow_eq_zero hPowZero
    have hLe : S u ≤ S a := hAnti (by simpa using ha_nonneg) (by simpa using hu.le) ha_le_u
    have : S u ≤ 0 := by simpa [hSa_zero] using hLe
    linarith

/-- Additivity on `ℝ≥0` rewrites subtraction inside the domain. -/
private lemma nonnegAdditive_sub_eq {F : ℝ → ℝ}
    (hAdd : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → F (s + t) = F s + F t)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    F (t - s) = F t - F s := by
  -- compare `F t` with `F ((t - s) + s)` and solve the resulting linear identity.
  have hsum : F ((t - s) + s) = F (t - s) + F s := by
    exact hAdd (t - s) s (sub_nonneg.2 hst) hs
  have hEq : F t = F (t - s) + F s := by simpa [sub_add_cancel] using hsum
  linarith

/-- Extend a nonnegative additive function to an additive hom on all
of `ℝ` by odd reflection. -/
private lemma nonnegAdditive_toAddMonoidHom {F : ℝ → ℝ}
    (hZero : F 0 = 0)
    (hAdd : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → F (s + t) = F s + F t) :
    ∃ G : ℝ →+ ℝ, ∀ t : ℝ, 0 ≤ t → G t = F t := by
  -- reflect `F` oddly across the origin and check additivity by sign cases.
  let Gfun : ℝ → ℝ := fun x ↦ if 0 ≤ x then F x else -F (-x)
  have hG_add : ∀ x y : ℝ, Gfun (x + y) = Gfun x + Gfun y := by
    intro x y
    by_cases hx : 0 ≤ x
    · by_cases hy : 0 ≤ y
      · have hxy : 0 ≤ x + y := add_nonneg hx hy
        simp [Gfun, hxy, hx, hy, hAdd x y hx hy]
      · by_cases hxy : 0 ≤ x + y
        · have hneg_y : 0 ≤ -y := by linarith
          have hneg_y_le_x : -y ≤ x := by linarith
          calc
            Gfun (x + y) = F (x + y) := by simp [Gfun, hxy]
            _ = F (x - (-y)) := by congr 1; ring
            _ = F x - F (-y) := by
              rw [nonnegAdditive_sub_eq hAdd hneg_y hneg_y_le_x]
            _ = Gfun x + Gfun y := by
              simp [Gfun, hx, hy]
              ring
        · have hneg_y : 0 ≤ -y := by linarith
          have hx_le_neg_y : x ≤ -y := by linarith
          calc
            Gfun (x + y) = -F (-(x + y)) := by simp [Gfun, hxy]
            _ = -F ((-y) - x) := by congr 1; ring
            _ = -(F (-y) - F x) := by
              rw [nonnegAdditive_sub_eq hAdd hx hx_le_neg_y]
            _ = Gfun x + Gfun y := by
              simp [Gfun, hx, hy]
              ring
    · by_cases hy : 0 ≤ y
      · by_cases hxy : 0 ≤ x + y
        · have hneg_x : 0 ≤ -x := by linarith
          have hneg_x_le_y : -x ≤ y := by linarith
          calc
            Gfun (x + y) = F (x + y) := by simp [Gfun, hxy]
            _ = F (y - (-x)) := by congr 1; ring
            _ = F y - F (-x) := by
              rw [nonnegAdditive_sub_eq hAdd hneg_x hneg_x_le_y]
            _ = Gfun x + Gfun y := by
              simp [Gfun, hx, hy]
              ring
        · have hneg_x : 0 ≤ -x := by linarith
          have hy_le_neg_x : y ≤ -x := by linarith
          calc
            Gfun (x + y) = -F (-(x + y)) := by simp [Gfun, hxy]
            _ = -F ((-x) - y) := by congr 1; ring
            _ = -(F (-x) - F y) := by
              rw [nonnegAdditive_sub_eq hAdd hy hy_le_neg_x]
            _ = Gfun x + Gfun y := by
              simp [Gfun, hx, hy]
              ring
      · have hxy : ¬ 0 ≤ x + y := by linarith
        have hneg_x : 0 ≤ -x := by linarith
        have hneg_y : 0 ≤ -y := by linarith
        calc
          Gfun (x + y) = -F (-(x + y)) := by simp [Gfun, hxy]
          _ = -F ((-x) + (-y)) := by congr 1; ring
          _ = -(F (-x) + F (-y)) := by rw [hAdd (-x) (-y) hneg_x hneg_y]
          _ = Gfun x + Gfun y := by
            simp [Gfun, hx, hy]
            ring
  refine ⟨
    { toFun := Gfun
      map_zero' := by simp [Gfun, hZero]
      map_add' := hG_add }, ?_⟩
  intro t ht
  simp [Gfun, ht]

/-- A monotone additive function on `ℝ≥0` is determined by its value
at `1`. -/
private lemma monotoneAdditiveOn_nonneg_eq_mul {F : ℝ → ℝ}
    (hZero : F 0 = 0)
    (hAdd : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → F (s + t) = F s + F t)
    (hMono : MonotoneOn F (Set.Ici 0)) :
    ∀ t : ℝ, 0 ≤ t → F t = t * F 1 := by
  -- The monotone additive extension is measurable, hence continuous and real-linear.
  rcases nonnegAdditive_toAddMonoidHom hZero hAdd with ⟨G, hG_eq⟩
  have hG_nonneg : ∀ x : ℝ, 0 ≤ x → 0 ≤ G x := by
    intro x hx
    have hFx_ge : F 0 ≤ F x := hMono (by simp) (by simpa using hx) hx
    rw [hG_eq x hx]
    simpa [hZero] using hFx_ge
  have hG_mono : Monotone (G : ℝ → ℝ) := (monotone_iff_map_nonneg G).2 hG_nonneg
  have hG_meas : Measurable G := hG_mono.measurable
  have ⟨s, hs, hs_bdd⟩ := G.exists_nhds_isBounded hG_meas 0
  have hG_cont : Continuous G := G.continuous_of_isBounded_nhds_zero hs hs_bdd
  let L : ℝ →L[ℝ] ℝ := G.toRealLinearMap hG_cont
  have hG_linear : ∀ x : ℝ, G x = x * G 1 := by
    intro x
    simpa [L, smul_eq_mul] using (L.map_smul x (1 : ℝ))
  intro t ht
  -- compare `F` with its additive extension on the nonnegative half-line.
  calc
    F t = G t := by symm; exact hG_eq t ht
    _ = t * G 1 := hG_linear t
    _ = t * F 1 := by rw [hG_eq 1 zero_le_one]

/-- A positive, antitone, multiplicative survival function on
`ℝ≥0` with tail limit `0` is an exponential tail. -/
private lemma memorylessSurvival_eq_exp {S : ℝ → ℝ}
    (hZero : S 0 = 1)
    (hPos : ∀ t : ℝ, 0 ≤ t → 0 < S t)
    (hMul : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → S (s + t) = S s * S t)
    (hAnti : AntitoneOn S (Set.Ici 0))
    (hLimit : Tendsto S atTop (𝓝 0)) :
    ∃ θ > 0, ∀ t : ℝ, 0 ≤ t → S t = Real.exp (-(θ * t)) := by
  let F : ℝ → ℝ := fun t ↦ -Real.log (S t)
  have hF_zero : F 0 = 0 := by
    -- the logarithmic normalization preserves the origin.
    rw [show F 0 = -Real.log (S 0) by rfl, hZero, Real.log_one, neg_zero]
  have hF_add : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → F (s + t) = F s + F t := by
    intro s t hs ht
    -- the multiplicative tail law becomes additivity after taking `-log`.
    rw [show F (s + t) = -Real.log (S (s + t)) by rfl]
    rw [hMul s t hs ht, Real.log_mul (ne_of_gt (hPos s hs)) (ne_of_gt (hPos t ht))]
    ring
  have hF_mono : MonotoneOn F (Set.Ici 0) := by
    intro a ha b hb hab
    -- `S` is antitone, so `-log ∘ S` is monotone on positive inputs.
    have hSb_le_hSa : S b ≤ S a := hAnti ha hb hab
    have hlog : Real.log (S b) ≤ Real.log (S a) := Real.log_le_log (hPos b hb) hSb_le_hSa
    linarith
  have hF_linear := monotoneAdditiveOn_nonneg_eq_mul hF_zero hF_add hF_mono
  have hS1_pos : 0 < S 1 := hPos 1 zero_le_one
  have hS1_le_one : S 1 ≤ 1 := by
    have hStep : S 1 ≤ S 0 := hAnti (by simp) (by simp) zero_le_one
    simpa [hZero] using hStep
  have hS1_lt_one : S 1 < 1 := by
    by_contra hNot
    have hS1_eq : S 1 = 1 := le_antisymm hS1_le_one (not_lt.mp hNot)
    have hNatOne : ∀ n : ℕ, S (n : ℝ) = 1 := by
      intro n
      induction n with
      | zero =>
          simpa using hZero
      | succ n ih =>
          calc
            S ((Nat.succ n : ℕ) : ℝ) = S ((n : ℝ) + 1) := by norm_num
            _ = S (n : ℝ) * S 1 := by
              rw [hMul (n : ℝ) 1 (by exact_mod_cast Nat.zero_le n) zero_le_one]
            _ = 1 := by simp [ih, hS1_eq]
    have hNatLimit : Tendsto (fun n : ℕ ↦ S (n : ℝ)) atTop (𝓝 0) := by
      change Tendsto (S ∘ (fun n : ℕ ↦ (n : ℝ))) atTop (𝓝 0)
      exact hLimit.comp tendsto_natCast_atTop_atTop
    have hConstLimit : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 0) := by
      convert hNatLimit using 1
      ext n
      simp [hNatOne]
    have : (1 : ℝ) = 0 := (tendsto_const_nhds_iff).1 hConstLimit
    norm_num at this
  let θ : ℝ := F 1
  refine ⟨θ, ?_, ?_⟩
  · -- Proof comment: the tail at `1` lies strictly between `0` and `1`, so its log is negative.
    dsimp [θ, F]
    exact neg_pos.mpr (Real.log_neg hS1_pos hS1_lt_one)
  · intro t ht
    have hFt : F t = t * θ := by
      simpa [θ] using hF_linear t ht
    have hLog : Real.log (S t) = -(θ * t) := by
      rw [mul_comm t θ] at hFt
      dsimp [F] at hFt
      linarith
    -- exponentiate the linearized logarithm to recover the tail itself.
    calc
      S t = Real.exp (Real.log (S t)) := by rw [Real.exp_log (hPos t ht)]
      _ = Real.exp (-(θ * t)) := by rw [hLog]

/-- A strictly positive random variable with a memoryless tail has
an exponential law of positive rate. -/
private lemma memorylessTail_hasLaw_expMeasure
    (hX_meas : Measurable X) (hX_pos : ∀ᵐ ω ∂P, 0 < X ω)
    (hTail : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t →
      P (X ⁻¹' Ioi (t + s)) = P (X ⁻¹' Ioi t) * P (X ⁻¹' Ioi s)) :
    ∃ θ > 0, HasLaw X (expMeasure θ) P := by
  -- Classify the pushforward tail and use it to recover the law.
  let μ : Measure ℝ := Measure.map X P
  have hMapProb : IsProbabilityMeasure μ :=
    MeasureTheory.Measure.isProbabilityMeasure_map hX_meas.aemeasurable
  let S : ℝ → ℝ := fun t ↦ μ.real (Ioi t)
  have hFiniteTail (t : ℝ) : μ (Ioi t) ≠ ∞ :=
    ne_top_of_le_ne_top (hMapProb.measure_univ ▸ ENNReal.one_ne_top)
      (measure_mono (subset_univ _))
  have hMapIoi : ∀ t : ℝ, μ (Ioi t) = P (X ⁻¹' Ioi t) := by
    intro t
    simpa [μ] using
      (MeasureTheory.Measure.map_apply (μ := P) (f := X) hX_meas measurableSet_Ioi
        (s := Ioi t))
  have hIoi_zero_one : P (X ⁻¹' Ioi (0 : ℝ)) = 1 := by
    exact (mem_ae_iff_prob_eq_one (μ := P) (hX_meas measurableSet_Ioi)).1 hX_pos
  have hZero : S 0 = 1 := by
    simp [S, MeasureTheory.Measure.real_def, hMapIoi 0, hIoi_zero_one]
  have hNonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ S t := by
    intro t ht
    simp [S, MeasureTheory.Measure.real_def]
  have hAnti : AntitoneOn S (Set.Ici 0) := by
    intro x hx y hy hxy
    have hIoi_mono : μ (Ioi y) ≤ μ (Ioi x) := MeasureTheory.measure_mono (Ioi_subset_Ioi hxy)
    simpa [S, MeasureTheory.Measure.real_def] using
      (ENNReal.toReal_mono (hFiniteTail _) hIoi_mono :
        (μ (Ioi y)).toReal ≤ (μ (Ioi x)).toReal)
  have hMulS : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → S (s + t) = S s * S t := by
    intro s t hs ht
    have hTailEq :
        μ (Ioi (s + t)) = μ (Ioi s) * μ (Ioi t) := by
      rw [hMapIoi (s + t), hMapIoi s, hMapIoi t, hTail t s ht hs, mul_comm]
    exact (by
      simpa [S, MeasureTheory.Measure.real_def, ENNReal.toReal_mul] using
        congrArg ENNReal.toReal hTailEq)
  have hSmall : ∃ u > 0, 0 < S u := by
    have hUnion :
        X ⁻¹' Ioi (0 : ℝ) = ⋃ n : ℕ, X ⁻¹' Ioi (1 / (n + 1 : ℝ)) := by
      ext ω
      constructor
      · intro hω
        have hω_pos : 0 < X ω := hω
        rcases exists_nat_one_div_lt hω_pos with ⟨n, hn⟩
        exact mem_iUnion.2 ⟨n, hn⟩
      · intro hω
        rcases mem_iUnion.1 hω with ⟨n, hn⟩
        exact lt_trans (by positivity : 0 < 1 / (n + 1 : ℝ)) hn
    by_contra hNo
    have hEachZero : ∀ n : ℕ, P (X ⁻¹' Ioi (1 / (n + 1 : ℝ))) = 0 := by
      intro n
      by_contra hn
      have hTailPos : 0 < S (1 / (n + 1 : ℝ)) := by
        have hMeasureNeZero : μ (Ioi (1 / (n + 1 : ℝ))) ≠ 0 := by
          rw [hMapIoi (1 / (n + 1 : ℝ))]
          exact hn
        simpa [S, MeasureTheory.Measure.real_def] using
          (ENNReal.toReal_pos hMeasureNeZero (hFiniteTail _))
      exact hNo ⟨1 / (n + 1 : ℝ), by positivity, hTailPos⟩
    have hUnionZero : P (⋃ n : ℕ, X ⁻¹' Ioi (1 / (n + 1 : ℝ))) = 0 := by
      exact MeasureTheory.measure_iUnion_null hEachZero
    have hUnionOne : P (⋃ n : ℕ, X ⁻¹' Ioi (1 / (n + 1 : ℝ))) = 1 := by
      simpa [hUnion] using hIoi_zero_one
    rw [hUnionZero] at hUnionOne
    norm_num at hUnionOne
  have hPosS : ∀ t : ℝ, 0 ≤ t → 0 < S t :=
    survivalFunctionPos_of_memoryless hZero hNonneg hAnti hMulS hSmall
  have hLimitS : Tendsto S atTop (𝓝 0) := by
    have hTailReal : ∀ t : ℝ, S t = 1 - cdf μ t := by
      intro t
      simpa [S, @cdf_eq_real μ hMapProb] using
        (@probReal_compl_eq_one_sub ℝ _ μ (Iic t) hMapProb measurableSet_Iic)
    have hOneMinus :
        Tendsto (fun t : ℝ ↦ 1 - cdf μ t) atTop (𝓝 0) := by
      have hOne : Tendsto (fun _ : ℝ ↦ (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
      simpa using hOne.sub (tendsto_cdf_atTop μ)
    have hTailRealFun : S = fun t : ℝ ↦ 1 - cdf μ t := by
      funext t
      exact hTailReal t
    simpa [hTailRealFun] using hOneMinus
  rcases memorylessSurvival_eq_exp hZero hPosS hMulS hAnti hLimitS with ⟨θ, hθ, hExp⟩
  refine ⟨θ, hθ, ?_⟩
  have hTailEq : ∀ t : ℝ, 0 ≤ t → P (X ⁻¹' Ioi t) = expMeasure θ (Ioi t) := by
    intro t ht
    calc
      P (X ⁻¹' Ioi t) = μ (Ioi t) := by rw [← hMapIoi t]
      _ = ENNReal.ofReal (S t) := by
        change μ (Ioi t) = ENNReal.ofReal (μ.real (Ioi t))
        exact (MeasureTheory.ofReal_measureReal (hFiniteTail t)).symm
      _ = ENNReal.ofReal (Real.exp (-(θ * t))) := by rw [hExp t ht]
      _ = expMeasure θ (Ioi t) := by rw [expMeasure_Ioi_eq_exp_of_nonneg hθ ht]
  exact hasLaw_expMeasure_of_tail_eq_on_nonneg hθ hX_meas hX_pos hTailEq

-- Proof sketch: for the forward implication, use `cdf_expMeasure_eq` to identify the survival
-- function of `expMeasure θ` as `exp (-θ t)` and then derive the multiplicative tail identity
-- `P[X > t + s] = P[X > t] * P[X > s]`. For the reverse implication, show that this tail identity
-- forces the survival function `t ↦ P {ω | t < X ω}` to solve the multiplicative Cauchy equation
-- on `ℝ≥0`; positivity and measurability then identify it with `exp (-θ t)` for some `θ > 0`,
-- yielding `HasLaw X (expMeasure θ) P`.
/-- A measurable, almost surely strictly positive real random variable on a probability
space is exponentially distributed for some rate if and only if its tail probabilities are memoryless,
equivalently `P[X > t + s] = P[X > t] * P[X > s]` for all `s, t ≥ 0`. -/
theorem exists_hasLaw_expMeasure_iff_memoryless
    (hX_meas : Measurable X) (hX_pos : ∀ᵐ ω ∂P, 0 < X ω) :
    (∃ θ > 0, HasLaw X (expMeasure θ) P) ↔
      ∀ s t : ℝ, 0 ≤ s → 0 ≤ t →
        P (X ⁻¹' Ioi (t + s)) = P (X ⁻¹' Ioi t) * P (X ⁻¹' Ioi s) := by
  constructor
  · rintro ⟨θ, hθ, hLaw⟩ s t hs ht
    -- transport the three tail events through the pushforward law of `X`.
    have hPreimage :
        ∀ r : ℝ, P (X ⁻¹' Ioi r) = expMeasure θ (Ioi r) :=
      fun r ↦ hLaw.measure_eq (p := fun x ↦ r < x) measurableSet_Ioi
    calc
      P (X ⁻¹' Ioi (t + s)) = expMeasure θ (Ioi (t + s)) := hPreimage (t + s)
      _ = ENNReal.ofReal (Real.exp (-(θ * (t + s)))) := by
        rw [expMeasure_Ioi_eq_exp_of_nonneg hθ (add_nonneg ht hs)]
      _ =
          ENNReal.ofReal (Real.exp (-(θ * t))) *
            ENNReal.ofReal (Real.exp (-(θ * s))) := by
          rw [← ENNReal.ofReal_mul (show 0 ≤ Real.exp (-(θ * t)) by positivity)]
          congr 1
          rw [← Real.exp_add]
          congr 1
          ring
      _ = expMeasure θ (Ioi t) * expMeasure θ (Ioi s) := by
        rw [← expMeasure_Ioi_eq_exp_of_nonneg hθ ht, ← expMeasure_Ioi_eq_exp_of_nonneg hθ hs]
      _ = P (X ⁻¹' Ioi t) * P (X ⁻¹' Ioi s) := by rw [← hPreimage t, ← hPreimage s]
  · intro hTail
    -- the remaining work is the survival-function classification encoded in the
    -- logarithmic argument.
    exact memorylessTail_hasLaw_expMeasure hX_meas hX_pos hTail

-- Proof sketch: rewrite the law statement as the fixed-rate multiplicative tail identity
-- `P[X > t + s] = expMeasure θ (Ioi t) * P[X > s]`. This keeps the main characterization in
-- canonical `HasLaw`/measure form and avoids conditioning on null tail events.
/-- A measurable, almost surely strictly positive real random variable has law `expMeasure θ`
with `θ > 0` exactly when its tail probabilities satisfy the fixed-rate memoryless identity
`P[X > t + s] = expMeasure θ (Ioi t) * P[X > s]` for all `s, t ≥ 0`. -/
theorem hasLaw_expMeasure_iff_tail_eq_expMeasure_mul_tail
    {θ : ℝ} (hθ : 0 < θ) (hX_meas : Measurable X) (hX_pos : ∀ᵐ ω ∂P, 0 < X ω) :
    HasLaw X (expMeasure θ) P ↔
      ∀ s t : ℝ, 0 ≤ s → 0 ≤ t →
        P (X ⁻¹' Ioi (t + s)) = expMeasure θ (Ioi t) * P (X ⁻¹' Ioi s) := by
  constructor
  · intro hLaw s t hs ht
    -- rewrite both tail events through the pushforward law of `X`.
    have hPreimage :
        ∀ r : ℝ, P (X ⁻¹' Ioi r) = expMeasure θ (Ioi r) :=
      fun r ↦ hLaw.measure_eq (p := fun x ↦ r < x) measurableSet_Ioi
    calc
      P (X ⁻¹' Ioi (t + s)) = expMeasure θ (Ioi (t + s)) := hPreimage (t + s)
      _ = ENNReal.ofReal (Real.exp (-(θ * (t + s)))) := by
        rw [expMeasure_Ioi_eq_exp_of_nonneg hθ (add_nonneg ht hs)]
      _ =
          ENNReal.ofReal (Real.exp (-(θ * t))) *
            ENNReal.ofReal (Real.exp (-(θ * s))) := by
          rw [← ENNReal.ofReal_mul (show 0 ≤ Real.exp (-(θ * t)) by positivity)]
          congr 1
          rw [← Real.exp_add]
          congr 1
          ring
      _ = expMeasure θ (Ioi t) * expMeasure θ (Ioi s) := by
        rw [← expMeasure_Ioi_eq_exp_of_nonneg hθ ht, ← expMeasure_Ioi_eq_exp_of_nonneg hθ hs]
      _ = expMeasure θ (Ioi t) * P (X ⁻¹' Ioi s) := by rw [hPreimage s]
  · intro hTail
    -- Set `s = 0` to recover the strict upper tail, then compare cdfs.
    have hIoi_zero_one : P (X ⁻¹' Ioi (0 : ℝ)) = 1 :=
      (mem_ae_iff_prob_eq_one (μ := P) (hX_meas measurableSet_Ioi)).1 hX_pos
    apply hasLaw_expMeasure_of_tail_eq_on_nonneg hθ hX_meas hX_pos
    intro t ht
    simpa [hIoi_zero_one] using hTail 0 t le_rfl ht

-- Proof sketch: combine the canonical tail characterization with the explicit exponential tail
-- formula `expMeasure θ (Ioi t) = exp (-θ t)` for `t ≥ 0`, obtained from `cdf_expMeasure_eq`.
/-- A measurable, almost surely strictly positive real random variable has exponential law
of rate `θ > 0` exactly when its tail probabilities satisfy the explicit fixed-rate identity
`P[X > t + s] = exp (-θ t) * P[X > s]` for all `s, t ≥ 0`. -/
theorem hasLaw_expMeasure_iff_tail_eq_exp_mul_tail
    {θ : ℝ} (hθ : 0 < θ) (hX_meas : Measurable X) (hX_pos : ∀ᵐ ω ∂P, 0 < X ω) :
    HasLaw X (expMeasure θ) P ↔
      ∀ s t : ℝ, 0 ≤ s → 0 ≤ t →
        P (X ⁻¹' Ioi (t + s)) =
          ENNReal.ofReal (Real.exp (-(θ * t))) * P (X ⁻¹' Ioi s) := by
  constructor
  · intro hLaw s t hs ht
    -- rewrite the canonical fixed-rate factor with the exponential tail formula.
    have hFixed :=
      (hasLaw_expMeasure_iff_tail_eq_expMeasure_mul_tail hθ hX_meas hX_pos).1 hLaw
        s t hs ht
    rw [expMeasure_Ioi_eq_exp_of_nonneg hθ ht] at hFixed
    simpa using hFixed
  · intro hTail
    -- convert the explicit factor back to the canonical `expMeasure` tail.
    refine
      (hasLaw_expMeasure_iff_tail_eq_expMeasure_mul_tail hθ hX_meas hX_pos).2 ?_
    intro s t hs ht
    have hStep := hTail s t hs ht
    rw [expMeasure_Ioi_eq_exp_of_nonneg hθ ht]
    simpa using hStep

end

/-- Under a product of positive-rate exponential laws, the integral of the indicator of
`{(x, y) | x < y}` is the first marginal's average of the second marginal's strict upper tail. -/
private lemma integral_indicator_lt_expMeasure_prod {θ ρ : ℝ} (hθ : 0 < θ) (hρ : 0 < ρ) :
    ∫ z, Set.indicator {p : ℝ × ℝ | p.1 < p.2} (fun _ ↦ (1 : ℝ)) z
        ∂((expMeasure θ).prod (expMeasure ρ)) =
      ∫ x, (expMeasure ρ).real (Set.Ioi x) ∂expMeasure θ := by
  have hFinθ : IsFiniteMeasure (expMeasure θ) :=
    ⟨by rw [(isProbabilityMeasure_expMeasure hθ).measure_univ]; exact ENNReal.one_lt_top⟩
  have hFinρ : IsFiniteMeasure (expMeasure ρ) :=
    ⟨by rw [(isProbabilityMeasure_expMeasure hρ).measure_univ]; exact ENNReal.one_lt_top⟩
  have hFinProd := @Measure.prod.instIsFiniteMeasure _ _ _ _ _ _ hFinθ hFinρ
  have hIntegrable :
      Integrable (Set.indicator {p : ℝ × ℝ | p.1 < p.2} (fun _ ↦ (1 : ℝ)))
        ((expMeasure θ).prod (expMeasure ρ)) := by
    exact ((integrable_const_iff_isFiniteMeasure one_ne_zero).2 hFinProd).indicator
      (measurableSet_lt measurable_fst measurable_snd)
  -- Fubini computes the integral by vertical sections.
  rw [@integral_prod ℝ ℝ ℝ _ _ _ _ _
    (@instSFiniteOfSigmaFinite _ _ _ (@IsFiniteMeasure.toSigmaFinite _ _ _ hFinρ)) _
    (@instSFiniteOfSigmaFinite _ _ _ (@IsFiniteMeasure.toSigmaFinite _ _ _ hFinθ)) _ hIntegrable]
  refine integral_congr_ae ?_
  filter_upwards with x
  -- At a fixed first coordinate `x`, the vertical section of the region is `Ioi x`.
  have hSection :
      (fun y ↦ Set.indicator {p : ℝ × ℝ | p.1 < p.2} (fun _ ↦ (1 : ℝ)) (x, y)) =
        Set.indicator (Set.Ioi x) (fun _ ↦ (1 : ℝ)) := by
    funext y
    simp [Set.indicator]
  rw [hSection]
  exact integral_indicator_one measurableSet_Ioi

/-- The strict upper-tail mass of an exponential law of positive rate `ρ` is
`Real.exp (-(ρ * x))` for nonnegative thresholds `x` and `1` for negative thresholds. -/
theorem expMeasure_real_Ioi {ρ x : ℝ} (hρ : 0 < ρ) :
    (expMeasure ρ).real (Set.Ioi x) = if 0 ≤ x then Real.exp (-(ρ * x)) else 1 := by
  have hProb := isProbabilityMeasure_expMeasure hρ
  -- Compute the strict tail as the complement of the CDF on the closed lower ray.
  rw [← Set.compl_Iic,
    @probReal_compl_eq_one_sub _ _ _ (Set.Iic x) hProb measurableSet_Iic,
    ← @cdf_eq_real (expMeasure ρ) hProb x, cdf_expMeasure_eq hρ x]
  by_cases hx : 0 ≤ x <;> simp [hx]

/-- The average of the survival function of a positive-rate exponential law with rate `ρ`
against a positive-rate exponential law with rate `θ` is `θ / (θ + ρ)`. -/
private lemma integral_expMeasure_survival {θ ρ : ℝ} (hθ : 0 < θ) (hρ : 0 < ρ) :
    ∫ x, (if 0 ≤ x then Real.exp (-(ρ * x)) else 1) ∂expMeasure θ = θ / (θ + ρ) := by
  -- Rewrite `expMeasure θ` by its density and evaluate the remaining exponential
  -- integral on `(0, ∞)` using the Gamma-function identity at shape parameter `1`.
  rw [integral_expMeasure_eq_integral_density hθ]
  have hIndicator :
      (fun x ↦ exponentialPDFReal θ x * (if 0 ≤ x then Real.exp (-(ρ * x)) else 1)) =
        Set.indicator (Set.Ici 0) (fun x ↦ θ * Real.exp (-((θ + ρ) * x))) := by
    funext x
    by_cases hx : 0 ≤ x
    · simp [exponentialPDFReal, gammaPDFReal, hx]
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    · simp [exponentialPDFReal, gammaPDFReal, hx]
  rw [hIndicator, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi]
  have hRewrite :
      (fun x ↦ θ * Real.exp (-((θ + ρ) * x))) =
        fun x ↦ θ * (x ^ ((1 : ℝ) - 1) * Real.exp (-((θ + ρ) * x))) := by
    -- Use the Gamma integral with shape parameter `1`.
    funext x
    rw [show ((1 : ℝ) - 1) = 0 by norm_num, Real.rpow_zero]
    ring
  rw [hRewrite, integral_const_mul,
    Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 1) (r := θ + ρ) (by norm_num) (add_pos hθ hρ)]
  rw [Real.Gamma_one, Real.rpow_one]
  simp [div_eq_mul_inv]

/-- For independent real random variables with exponential laws of positive rates `θ` and `ρ`,
the probability that the first variable is strictly smaller than the second is `θ / (θ + ρ)`. -/
theorem IndepFun.measureReal_lt_of_hasLaw_expMeasure
    {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {X Y : Ω → ℝ} {θ ρ : ℝ}
    (hX : HasLaw X (expMeasure θ) P)
    (hY : HasLaw Y (expMeasure ρ) P)
    (hXY : X ⟂ᵢ[P] Y)
    (hθ : 0 < θ) (hρ : 0 < ρ) :
    P.real {ω | X ω < Y ω} = θ / (θ + ρ) := by
  have hProb := hX.isProbabilityMeasure_iff.2 (isProbabilityMeasure_expMeasure hθ)
  have hFinite : IsFiniteMeasure P :=
    ⟨by rw [hProb.measure_univ]; exact ENNReal.one_lt_top⟩
  -- Independence gives the product of the two marginal laws as the law of the pair.
  have hPair := @IndepFun.hasLaw_prod Ω ℝ _ _ X _ P hFinite ℝ _ _ Y hX hY hXY
  have hRegion : MeasurableSet {p : ℝ × ℝ | p.1 < p.2} :=
    measurableSet_lt measurable_fst measurable_snd
  calc
    P.real {ω | X ω < Y ω} =
        ((expMeasure θ).prod (expMeasure ρ)).real {p : ℝ × ℝ | p.1 < p.2} :=
      -- Transport the strict-order event along the joint law of the pair.
      hPair.measureReal_eq hRegion
    _ = ∫ z, Set.indicator {p : ℝ × ℝ | p.1 < p.2} (fun _ ↦ (1 : ℝ)) z
        ∂((expMeasure θ).prod (expMeasure ρ)) :=
      (integral_indicator_one hRegion).symm
    _ = ∫ x, (expMeasure ρ).real (Set.Ioi x) ∂expMeasure θ :=
      integral_indicator_lt_expMeasure_prod hθ hρ
    _ = ∫ x, (if 0 ≤ x then Real.exp (-(ρ * x)) else 1) ∂expMeasure θ := by
      refine integral_congr_ae ?_
      filter_upwards with x
      rw [expMeasure_real_Ioi hρ]
    _ = θ / (θ + ρ) := integral_expMeasure_survival hθ hρ

/-- The second moment of `expMeasure θ` is `2 / θ ^ 2`. -/
lemma integral_sq_expMeasure {θ : ℝ} (hθ : 0 < θ) :
    (∫ x, x ^ 2 ∂expMeasure θ) = 2 / θ ^ 2 := by
  have hGammaThree : Real.Gamma (3 : ℝ) = 2 := by
    rw [show (3 : ℝ) = 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num : (2 : ℝ) ≠ 0),
      show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one (by norm_num : (1 : ℝ) ≠ 0),
      Real.Gamma_one]
    norm_num
  -- The second moment is the same gamma integral with exponent parameter `3`.
  rw [integral_expMeasure_eq_integral_density hθ]
  have h_indicator :
      (fun x ↦ exponentialPDFReal θ x * x ^ 2) =
        Set.indicator (Set.Ici 0) (fun x ↦ (θ * Real.exp (-(θ * x))) * x ^ 2) := by
    funext x
    by_cases hx : 0 ≤ x
    · simp [exponentialPDFReal, gammaPDFReal, hx]
    · simp [exponentialPDFReal, gammaPDFReal, hx]
  rw [h_indicator, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi,
    show (fun x ↦ (θ * Real.exp (-(θ * x))) * x ^ 2) =
      fun x ↦ θ * (x ^ ((3 : ℝ) - 1) * Real.exp (-(θ * x))) by
        funext x
        rw [show ((3 : ℝ) - 1) = 2 by norm_num]
        rw [Real.rpow_two]
        ring,
    integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 3) (r := θ)
      (by norm_num) hθ]
  rw [hGammaThree, Real.rpow_ofNat (1 / θ) 3, one_div, inv_pow]
  field_simp [hθ.ne'] <;> ring

/-- For positive rate `θ`, the identity function is square-integrable under `expMeasure θ`. -/
lemma memLp_two_id_expMeasure {θ : ℝ} (hθ : 0 < θ) :
    MemLp id 2 (expMeasure θ) := by
  -- A nonzero second moment is enough to upgrade `x ↦ x^2` to an integrable function.
  refine (memLp_two_iff_integrable_sq (by fun_prop)).2 <| Integrable.of_integral_ne_zero ?_
  simpa [Pi.pow_apply] using show (∫ x, x ^ 2 ∂expMeasure θ) ≠ 0 by
    rw [integral_sq_expMeasure hθ]
    positivity

/-- The exponential distribution with rate `θ > 0` has mean `1 / θ`
and variance `1 / θ²`. -/
theorem expMeasure_mean_variance (θ : ℝ) (hθ : 0 < θ) :
    (∫ x, x ∂expMeasure θ) = 1 / θ ∧
      Var[id; expMeasure θ] = 1 / θ ^ 2 := by
  refine ⟨integral_id_expMeasure hθ, ?_⟩
  -- Rewrite the variance through the first two moments and substitute the computed values.
  have hVariance :
      Var[id; expMeasure θ] =
        (∫ x, x ^ 2 ∂expMeasure θ) - (∫ x, x ∂expMeasure θ) ^ 2 := by
    simpa [Pi.pow_apply] using
      (@variance_eq_sub ℝ _ (expMeasure θ) (isProbabilityMeasure_expMeasure hθ) id (memLp_two_id_expMeasure hθ))
  rw [hVariance, integral_sq_expMeasure hθ, integral_id_expMeasure hθ]
  field_simp [hθ.ne'] <;> ring

/-- Every singleton has zero mass under the exponential measure, which is given by a
Lebesgue density for every real rate. -/
instance instNullSingletonClassExpMeasure (a : ℝ) : NullSingletonClass (expMeasure a) := by
  unfold expMeasure gammaMeasure
  infer_instance

/-- Every singleton has zero mass under the exponential measure at any real rate. -/
theorem expMeasure_singleton_eq_zero (a t : ℝ) : expMeasure a ({t} : Set ℝ) = 0 :=
  measure_singleton t

/-- Under a product of a past measure and two exponential heads, the
boundary where the current black head matches a measurable past-dependent threshold has measure
zero. -/
lemma expProd_gapBoundary_eq_zero
    {P : Type*} [MeasurableSpace P] {ν : Measure P} [SFinite ν]
    {a b : ℝ} [SFinite (expMeasure a)] [SFinite (expMeasure b)] {g : P → ℝ}
    (hg : Measurable g) :
    (ν.prod ((expMeasure a).prod (expMeasure b)))
      {q : P × (ℝ × ℝ) | q.2.1 = g q.1} = 0 := by
  have hgraph :
      MeasurableSet {q : P × (ℝ × ℝ) | q.2.1 = g q.1} := by
    exact measurableSet_eq_fun measurable_snd.fst (hg.comp measurable_fst)
  -- Proof comment: Fubini reduces the boundary to singleton fibers in the black-head coordinate,
  -- and those singleton fibers have zero exponential mass.
  rw [Measure.prod_apply hgraph]
  refine lintegral_eq_zero_of_ae_eq_zero ?_
  refine Filter.Eventually.of_forall fun p ↦ ?_
  have hsection :
      {q : ℝ × ℝ | (p, q) ∈ {q : P × (ℝ × ℝ) | q.2.1 = g q.1}} =
        ({g p} : Set ℝ) ×ˢ (Set.univ : Set ℝ) := by
    ext q
    simp
  change ((expMeasure a).prod (expMeasure b))
      {q : ℝ × ℝ | (p, q) ∈ {q : P × (ℝ × ℝ) | q.2.1 = g q.1}} = 0
  rw [hsection, Measure.prod_prod]
  simp [expMeasure_singleton_eq_zero]


section

open scoped BigOperators

universe v

variable {Ω : Type u} {ι : Type v} [Fintype ι] [Nonempty ι] [MeasurableSpace Ω]
variable (P : Measure Ω) (X : ι → Ω → ℝ) (θ : ι → ℝ)

/-- The cumulative distribution function of the maximum of a finite nonempty independent
family of exponential random variables with positive rates `θ i` is the product of the
marginal exponential cumulative distribution functions. -/
theorem cdf_map_sampleMaximum_eq_prod_exp
    (h_indep : iIndepFun X P) (h_exp : ∀ i, HasLaw (X i) (expMeasure (θ i)) P)
    (_hθ : ∀ i, 0 < θ i) (x : ℝ) :
    cdf (P.map (sampleMaximum X)) x = ∏ i, cdf (expMeasure (θ i)) x :=
  cdf_map_sampleMaximum_eq_prod h_indep h_exp x

/-- The cumulative distribution function of the minimum of a finite nonempty independent
family of exponential random variables with positive rates `θ i` agrees with the exponential
CDF of rate `∑ i, θ i`. -/
theorem cdf_map_sampleMinimum_eq_exp
    (h_indep : iIndepFun X P) (h_exp : ∀ i, HasLaw (X i) (expMeasure (θ i)) P)
    (hθ : ∀ i, 0 < θ i) (x : ℝ) :
    cdf (P.map (sampleMinimum X)) x = cdf (expMeasure (∑ i, θ i)) x := by
  have hMeas := aemeasurable_sampleMinimum fun i ↦ (h_exp i).aemeasurable
  have hMap := @Measure.isProbabilityMeasure_map _ _ _ _ _ h_indep.isProbabilityMeasure _ hMeas
  have hSumθ : 0 < ∑ i, θ i := Finset.sum_pos (fun i _ ↦ hθ i) Finset.univ_nonempty
  -- The minimum is at most `x` precisely when the strict upper-tail event fails.
  have hLower : (P.map (sampleMinimum X)).real (Iic x) =
      1 - (P.map (sampleMinimum X)).real (Ioi x) := by
    simpa using
      (@probReal_compl_eq_one_sub ℝ _ (P.map (sampleMinimum X)) (Ioi x) hMap measurableSet_Ioi)
  rw [@cdf_eq_real _ hMap x, hLower, measureReal_map_sampleMinimum_Ioi_eq_prod h_indep h_exp,
    cdf_expMeasure_eq hSumθ x]
  simp_rw [fun i ↦ expMeasure_real_Ioi (x := x) (hθ i)]
  by_cases hx : 0 ≤ x
  · simp only [ite_eq_left hx]
    rw [← Real.exp_sum, Finset.sum_neg_distrib, ← Finset.sum_mul]
  · simp [hx]

/-- The minimum of a finite nonempty independent family of exponential random variables with
positive rates `θ i` has the exponential law of rate `∑ i, θ i`. -/
theorem hasLaw_sampleMinimum_expMeasure_sum
    (h_indep : iIndepFun X P) (h_exp : ∀ i, HasLaw (X i) (expMeasure (θ i)) P)
    (hθ : ∀ i, 0 < θ i) :
    HasLaw (sampleMinimum X) (expMeasure (∑ i, θ i)) P := by
  have hMeas := aemeasurable_sampleMinimum fun i ↦ (h_exp i).aemeasurable
  have hMap := @Measure.isProbabilityMeasure_map _ _ _ _ _ h_indep.isProbabilityMeasure _ hMeas
  have hSumθ : 0 < ∑ i, θ i := Finset.sum_pos (fun i _ ↦ hθ i) Finset.univ_nonempty
  have hExp := isProbabilityMeasure_expMeasure hSumθ
  exact ⟨hMeas, @Measure.eq_of_cdf _ _ hMap hExp
    (StieltjesFunction.ext (cdf_map_sampleMinimum_eq_exp P X θ h_indep h_exp hθ))⟩

end

end ProbabilityTheory
