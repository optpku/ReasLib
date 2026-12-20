/-
Copyright (c) 2026 Yuanhe Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, lean-stat-learning-theory, Yuanhe Zhang, Jason D. Lee, Fanghui Liu
Source: https://github.com/YuanheZ/lean-stat-learning-theory
-/
import ReasLib.Analysis.SpecialFunctions.LogIntegralBounds
import ReasLib.StatisticalLearning.LeastSquares.LinearRegression.EuclideanReduction
import ReasLib.StatisticalLearning.MetricEntropy
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Entropy Integral Bounds for Linear Regression

This file proves the entropy integral bound for linear regression.

## Main Definitions

* `linearEntropyIntegral`: The entropy integral for the linear regression localized ball

## Main Results

* `metricEntropy_linearLocalizedBall_le`: Metric entropy is bounded by d * log(1 + 2δ/ε)
* `linearEntropyIntegral_le`, `linearEntropyIntegral_rank_le`: Strict bounds at endpoint 2δ
* `linearEntropyIntegralENNReal_ne_top`, `linearEntropyIntegralENNReal_rank_ne_top`: Finiteness

-/

open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal

namespace LeastSquares

variable {n d : ℕ}

/-! ## Linear Entropy Integral Bound

For a nonempty sample and positive localization radius δ, the unnormalized entropy integral
over (0, 2δ] is strictly less than 4δ√d when the design is injective with positive column
dimension d. For a design of positive rank r it is strictly less than 4δ√r.

These bounds can be used in Dudley’s theorem to bound Rademacher complexity.
-/

/-- The entropy integral for the linear regression localized ball.
    This is ∫₀^D √(log N(ε, linearLocalizedBallImage)) dε -/
noncomputable def linearEntropyIntegral (n d : ℕ) (δ D : ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) : ℝ :=
  entropyIntegral (linearLocalizedBallImage n d δ x) D

/-- The metric entropy of the linear localized ball is bounded by d * log(1 + 2δ/ε).
    This follows from the covering number bound N(ε, s) ≤ (1 + 2δ/ε)^d. -/
lemma metricEntropy_linearLocalizedBall_le (hn : 0 < n) (hd : 0 < d)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hinj : Function.Injective (designMatrixMul x)) :
    metricEntropy ε (linearLocalizedBallImage n d δ x) ≤ d * Real.log (1 + 2 * δ / ε) := by
  -- Step 1: Get bounds on the covering number
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hε_scaled : 0 < ε * Real.sqrt n := mul_pos hε hsqrt_pos
  have hδ_nonneg : 0 ≤ δ := le_of_lt hδ
  -- Step 2: Use linearCoveringNumber_le_euclideanBall_d
  have hcov_lin := linearCoveringNumber_le_euclideanBall_d (s := ε) (δ := δ) hn hd x hinj
  -- Step 3: Get the Euclidean ball covering number bound (need Nonempty Fin d)
  have hball_bound := @coveringNumber_euclideanBall_le (Fin d) _
    (Fin.pos_iff_nonempty.mp hd) (δ * Real.sqrt n) (ε * Real.sqrt n)
    (mul_nonneg hδ_nonneg (le_of_lt hsqrt_pos)) hε_scaled
  -- Step 4: The RHS simplifies because (δ√n)/(ε√n) = δ/ε
  have h_simp : 1 + 2 * (δ * Real.sqrt n) / (ε * Real.sqrt n) = 1 + 2 * δ / ε := by
    have hsqrt_ne : Real.sqrt n ≠ 0 := ne_of_gt hsqrt_pos
    field_simp
  simp only [Fintype.card_fin] at hball_bound
  rw [h_simp] at hball_bound
  -- Step 5: Extract natural numbers from covering numbers and apply log bound
  unfold metricEntropy linearCoveringNumber at *
  have htb : TotallyBounded (linearLocalizedBallImage n d δ x) :=
    linearLocalizedBallImage_totallyBounded hn x δ
  have hfin : coveringNumber ε (linearLocalizedBallImage n d δ x) < ⊤ :=
    coveringNumber_lt_top_of_totallyBounded hε htb
  -- Get the natural number value
  split
  · -- Case: coveringNumber = ⊤ (contradicts hfin)
    rename_i heq
    rw [heq] at hfin
    exact absurd rfl (ne_of_lt hfin)
  · rename_i m hm
    -- m = coveringNumber ε (linearLocalizedBallImage)
    -- Need to show: metricEntropyOfNat m ≤ d * log(1 + 2δ/ε)
    -- The covering number of euclideanBall is finite
    have htb_ball : TotallyBounded (euclideanBall (δ * Real.sqrt n) : Set (EuclideanSpace ℝ (Fin d))) :=
      euclideanBall_totallyBounded _
    have hfin_ball : coveringNumber (ε * Real.sqrt n) (euclideanBall (δ * Real.sqrt n) : Set (EuclideanSpace ℝ (Fin d))) < ⊤ :=
      coveringNumber_lt_top_of_totallyBounded hε_scaled htb_ball
    have hne_ball : coveringNumber (ε * Real.sqrt n) (euclideanBall (δ * Real.sqrt n) : Set (EuclideanSpace ℝ (Fin d))) ≠ ⊤ :=
      ne_top_of_lt hfin_ball
    -- Extract natural number from ball covering number
    let m_ball := (coveringNumber (ε * Real.sqrt n) (euclideanBall (δ * Real.sqrt n) : Set (EuclideanSpace ℝ (Fin d)))).untop hne_ball
    have hm_ball_eq : coveringNumber (ε * Real.sqrt n) (euclideanBall (δ * Real.sqrt n) : Set (EuclideanSpace ℝ (Fin d))) = m_ball :=
      (WithTop.coe_untop _ hne_ball).symm
    -- m ≤ m_ball (using that euclideanBall = Metric.closedBall 0)
    have hm_le_ball : m ≤ m_ball := by
      rw [hm, hm_ball_eq] at hcov_lin
      exact WithTop.coe_le_coe.mp hcov_lin
    -- m_ball ≤ (1 + 2δ/ε)^d from hball_bound
    -- The untop values are the same since the covering numbers are definitionally equal
    have hball_le : (m_ball : ℝ) ≤ (1 + 2 * δ / ε) ^ d := by
      convert hball_bound using 2
    -- m ≤ (1 + 2δ/ε)^d
    have hm_le : (m : ℝ) ≤ (1 + 2 * δ / ε) ^ d := le_trans (Nat.cast_le.mpr hm_le_ball) hball_le
    -- Use metricEntropyOfNat_le_log
    have hN_pos : 1 < (1 + 2 * δ / ε) ^ d := by
      have hbase : 1 < 1 + 2 * δ / ε := by
        have : 0 < 2 * δ / ε := by positivity
        linarith
      have hd_ne : d ≠ 0 := Nat.pos_iff_ne_zero.mp hd
      exact one_lt_pow₀ hbase hd_ne
    calc metricEntropyOfNat m
        ≤ Real.log ((1 + 2 * δ / ε) ^ d) := metricEntropyOfNat_le_log hN_pos hm_le
      _ = d * Real.log (1 + 2 * δ / ε) := by
          rw [Real.log_pow]

/-- The square root entropy of the linear localized ball is bounded by √(d · log(1 + 2δ/ε)). -/
lemma sqrtEntropy_linearLocalizedBall_le (hn : 0 < n) (hd : 0 < d)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hinj : Function.Injective (designMatrixMul x)) :
    sqrtEntropy ε (linearLocalizedBallImage n d δ x) ≤ Real.sqrt (d * Real.log (1 + 2 * δ / ε)) := by
  unfold sqrtEntropy
  apply Real.sqrt_le_sqrt
  exact metricEntropy_linearLocalizedBall_le hn hd x hε hδ hinj

/-- The dudleyIntegrand for linear regression is bounded by the explicit entropy bound. -/
lemma dudleyIntegrand_linearLocalizedBall_le (hn : 0 < n) (hd : 0 < d)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hinj : Function.Injective (designMatrixMul x)) :
    dudleyIntegrand ε (linearLocalizedBallImage n d δ x) ≤
    ENNReal.ofReal (Real.sqrt (d * Real.log (1 + 2 * δ / ε))) := by
  unfold dudleyIntegrand
  apply ENNReal.ofReal_le_ofReal
  exact sqrtEntropy_linearLocalizedBall_le hn hd x hε hδ hinj

/-- The entropy integral for linear regression is bounded by the integral of the explicit bound.

    linearEntropyIntegral n d δ D x ≤ ∫₀^D √(d · log(1 + 2δ/ε)) dε

    This follows from bounding the sqrtEntropy integrand pointwise. -/
theorem linearEntropyIntegral_le_explicit (hn : 0 < n) (hd : 0 < d)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) {δ D : ℝ} (hδ : 0 < δ) (hDδ : D ≤ 2 * δ)
    (hinj : Function.Injective (designMatrixMul x)) :
    linearEntropyIntegral n d δ D x ≤
    ∫ ε in Set.Ioc 0 D, Real.sqrt (d * Real.log (1 + 2 * δ / ε)) := by
  unfold linearEntropyIntegral entropyIntegral entropyIntegralENNReal
  -- Bound the integrand pointwise (for a.e. ε in (0, D])
  have hbound : ∀ ε ∈ Set.Ioc (0 : ℝ) D,
      dudleyIntegrand ε (linearLocalizedBallImage n d δ x) ≤
      ENNReal.ofReal (Real.sqrt (d * Real.log (1 + 2 * δ / ε))) := fun ε hε =>
    dudleyIntegrand_linearLocalizedBall_le hn hd x hε.1 hδ hinj
  -- The explicit integrand is nonnegative
  have hnn : ∀ ε ∈ Set.Ioc (0 : ℝ) D, 0 ≤ Real.sqrt (d * Real.log (1 + 2 * δ / ε)) := by
    intro ε hε
    exact Real.sqrt_nonneg _
  -- Measurability of the explicit bound function
  have hmeas : Measurable (fun ε : ℝ => ENNReal.ofReal (Real.sqrt (d * Real.log (1 + 2 * δ / ε)))) := by
    apply ENNReal.measurable_ofReal.comp
    apply Measurable.sqrt
    apply Measurable.mul measurable_const
    apply Real.measurable_log.comp
    apply Measurable.add measurable_const
    apply Measurable.div measurable_const measurable_id
  -- Use lintegral_mono to bound the LHS
  have hmono : ∫⁻ ε in Set.Ioc (0 : ℝ) D, dudleyIntegrand ε (linearLocalizedBallImage n d δ x) ≤
      ∫⁻ ε in Set.Ioc (0 : ℝ) D, ENNReal.ofReal (Real.sqrt (d * Real.log (1 + 2 * δ / ε))) := by
    apply MeasureTheory.setLIntegral_mono hmeas
    intro ε hε
    exact hbound ε hε
  have hint : MeasureTheory.IntegrableOn
      (fun ε => Real.sqrt (d * Real.log (1 + 2 * δ / ε))) (Set.Ioc 0 D) :=
    Real.integrableOn_sqrt_nat_mul_log_one_add_two_mul_div hδ hDδ
  -- Convert ENNReal.toReal of lintegral
  apply ENNReal.toReal_le_of_le_ofReal
  · apply MeasureTheory.setIntegral_nonneg measurableSet_Ioc
    intro ε hε
    exact hnn ε hε
  calc (∫⁻ ε in Set.Ioc (0 : ℝ) D, dudleyIntegrand ε (linearLocalizedBallImage n d δ x))
      ≤ ∫⁻ ε in Set.Ioc (0 : ℝ) D, ENNReal.ofReal (Real.sqrt (d * Real.log (1 + 2 * δ / ε))) := hmono
    _ = ENNReal.ofReal (∫ ε in Set.Ioc (0 : ℝ) D, Real.sqrt (d * Real.log (1 + 2 * δ / ε))) := by
        rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal]
        · exact hint
        · apply MeasureTheory.ae_of_all
          intro ε
          exact Real.sqrt_nonneg _

/-- For a nonempty sample, positive radius δ, and an injective design of positive column
    dimension d, the entropy integral up to 2δ is strictly less than 4δ√d. The endpoint
    2δ bounds the diameter of the empirical localized ball image.

    This bound follows from:
    1. linearEntropyIntegral_le_explicit: bound by ∫₀^{2δ} √(d·log(1+2δ/ε)) dε
    2. Change of variables ε = 2δu: = 2δ · ∫₀^1 √(d·log(1+1/u)) du
    3. Comparison with ∫₀^1 √(d·log(1+2/u)) du (since log(1+1/u) ≤ log(1+2/u))
    4. Factor out √d and use the strict unit-interval bound by 2. -/
theorem linearEntropyIntegral_le (hn : 0 < n) (hd : 0 < d)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) {δ : ℝ} (hδ : 0 < δ)
    (hinj : Function.Injective (designMatrixMul x)) :
    linearEntropyIntegral n d δ (2*δ) x < 4 * δ * Real.sqrt d := by
  have hD : 0 < 2 * δ := by linarith
  have hDδ : 2 * δ ≤ 2 * δ := le_refl _
  -- Step 1: Apply linearEntropyIntegral_le_explicit
  have h1 := linearEntropyIntegral_le_explicit hn hd x hδ hDδ hinj
  -- Step 2: Convert set integral to interval integral
  have h2 : ∫ ε in Set.Ioc 0 (2*δ), Real.sqrt (d * Real.log (1 + 2 * δ / ε)) =
      ∫ ε in (0 : ℝ)..(2*δ), Real.sqrt (d * Real.log (1 + 2 * δ / ε)) := by
    rw [intervalIntegral.integral_of_le (by linarith : (0 : ℝ) ≤ 2 * δ)]
  -- Step 3: Change of variables ε = 2δu
  have h3 : ∫ ε in (0 : ℝ)..(2*δ), Real.sqrt (d * Real.log (1 + 2 * δ / ε)) =
      (2*δ) * ∫ u in (0 : ℝ)..1, Real.sqrt (d * Real.log (1 + 2 * δ / ((2*δ) * u))) := by
    have := @intervalIntegral.mul_integral_comp_mul_left 0 1
        (fun ε => Real.sqrt (d * Real.log (1 + 2 * δ / ε))) (2*δ)
    simp only [mul_zero, mul_one] at this
    exact this.symm
  -- Step 4: Simplify 2δ/(2δu) = 1/u for u > 0
  have h4 : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      Real.sqrt (d * Real.log (1 + 2 * δ / ((2*δ) * u))) =
      Real.sqrt (d * Real.log (1 + 1 / u)) := by
    intro u ⟨hu_pos, _⟩
    have h2δ_ne : (2 : ℝ) * δ ≠ 0 := by linarith
    congr 2
    rw [div_mul_eq_div_div, div_self h2δ_ne, one_div]
  have h4' : ∫ u in (0 : ℝ)..1, Real.sqrt (d * Real.log (1 + 2 * δ / ((2*δ) * u))) =
      ∫ u in (0 : ℝ)..1, Real.sqrt (d * Real.log (1 + 1 / u)) := by
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioc
    intro u hu
    cases' (lt_or_eq_of_le hu.2) with h h
    · -- Case u < 1: use h4
      exact h4 u ⟨hu.1, h⟩
    · -- Case u = 1: prove directly that both sides equal √(d * log 2)
      subst h
      simp only [mul_one, div_one]
      have h2δ_ne : (2 : ℝ) * δ ≠ 0 := by linarith
      rw [div_self h2δ_ne]
  -- Step 5: Bound log(1+1/u) ≤ log(1+2/u)
  have h5 : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      Real.sqrt (d * Real.log (1 + 1 / u)) ≤ Real.sqrt (d * Real.log (1 + 2 / u)) := by
    intro u ⟨hu_pos, hu_lt⟩
    apply Real.sqrt_le_sqrt
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg d)
    apply Real.log_le_log
    · have : 0 < 1 / u := by positivity
      linarith
    · have h1 : 1 / u ≤ 2 / u := by
        apply div_le_div_of_nonneg_right _ (le_of_lt hu_pos)
        norm_num
      linarith
  -- Step 6: Apply the strict unit-interval bound by 2
  have h6 : ∫ u in (0 : ℝ)..1, Real.sqrt (d * Real.log (1 + 2 / u)) =
      Real.sqrt d * ∫ u in (0 : ℝ)..1, Real.sqrt (Real.log (1 + 2 / u)) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro u _
    show Real.sqrt (d * Real.log (1 + 2 / u)) = Real.sqrt d * Real.sqrt (Real.log (1 + 2 / u))
    rw [Real.sqrt_mul (Nat.cast_nonneg d)]
  have h7 : ∫ u in (0 : ℝ)..1, Real.sqrt (Real.log (1 + 2 / u)) < 2 :=
    intervalIntegral.integral_sqrt_log_one_add_two_div_lt_two
  -- Combine all the bounds
  calc linearEntropyIntegral n d δ (2*δ) x
      ≤ ∫ ε in Set.Ioc 0 (2*δ), Real.sqrt (d * Real.log (1 + 2 * δ / ε)) := h1
    _ = ∫ ε in (0 : ℝ)..(2*δ), Real.sqrt (d * Real.log (1 + 2 * δ / ε)) := h2
    _ = (2*δ) * ∫ u in (0 : ℝ)..1, Real.sqrt (d * Real.log (1 + 2 * δ / ((2*δ) * u))) := h3
    _ = (2*δ) * ∫ u in (0 : ℝ)..1, Real.sqrt (d * Real.log (1 + 1 / u)) := by rw [h4']
    _ ≤ (2*δ) * ∫ u in (0 : ℝ)..1, Real.sqrt (d * Real.log (1 + 2 / u)) := by
        apply mul_le_mul_of_nonneg_left _ (by linarith)
        rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
        rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
        apply MeasureTheory.setIntegral_mono_on
        · -- Integrability of √(d·log(1+1/u)) on (0,1]
          rw [integrableOn_Ioc_iff_integrableOn_Ioo]
          apply MeasureTheory.Integrable.mono' (Real.integrableOn_sqrt_nat_mul_log_bound_Ioo d)
          · exact (Real.measurable_sqrt_nat_mul_log_one_add_div d 1).aestronglyMeasurable
          · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioo] with u hu
            rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
            calc Real.sqrt (d * Real.log (1 + 1 / u))
                ≤ Real.sqrt (d * Real.log (1 + 2 / u)) := h5 u hu
              _ ≤ Real.sqrt d * (Real.sqrt (Real.log 3) + Real.sqrt (-Real.log u)) := by
                  rw [Real.sqrt_mul (Nat.cast_nonneg d)]
                  exact mul_le_mul_of_nonneg_left (Real.sqrt_log_one_add_two_div_le hu)
                    (Real.sqrt_nonneg d)
        · -- Integrability of √(d·log(1+2/u)) on (0,1]
          rw [integrableOn_Ioc_iff_integrableOn_Ioo]
          apply MeasureTheory.Integrable.mono' (Real.integrableOn_sqrt_nat_mul_log_bound_Ioo d)
          · exact (Real.measurable_sqrt_nat_mul_log_one_add_div d 2).aestronglyMeasurable
          · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioo] with u hu
            rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
                Real.sqrt_mul (Nat.cast_nonneg d)]
            exact mul_le_mul_of_nonneg_left (Real.sqrt_log_one_add_two_div_le hu)
              (Real.sqrt_nonneg d)
        · exact measurableSet_Ioc
        · intro u hu
          cases' (lt_or_eq_of_le hu.2) with h h
          · -- Case u < 1: use h5
            exact h5 u ⟨hu.1, h⟩
          · -- Case u = 1: prove directly √(d * log 2) ≤ √(d * log 3)
            subst h
            simp only [div_one]
            norm_num only
            apply Real.sqrt_le_sqrt
            apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg d)
            apply Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≤ 3)
    _ = (2*δ) * (Real.sqrt d * ∫ u in (0 : ℝ)..1, Real.sqrt (Real.log (1 + 2 / u))) := by rw [h6]
    _ < (2*δ) * (Real.sqrt d * 2) := by
        apply mul_lt_mul_of_pos_left _ hD
        apply mul_lt_mul_of_pos_left h7 (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd))
    _ = 4 * δ * Real.sqrt d := by ring

/-- The entropy integral ENNReal for linear regression is finite.
    For a nonempty sample, positive radius and column dimension, and an injective design,
    the integrable logarithmic majorant gives finiteness at endpoint 2δ. -/
lemma linearEntropyIntegralENNReal_ne_top (hn : 0 < n) (hd : 0 < d)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) {δ : ℝ} (hδ : 0 < δ)
    (hinj : Function.Injective (designMatrixMul x)) :
    entropyIntegralENNReal (linearLocalizedBallImage n d δ x) (2*δ) ≠ ⊤ := by
  -- The dudleyIntegrand is bounded pointwise
  have hbound_dudley : ∀ ε ∈ Set.Ioc (0 : ℝ) (2*δ),
      dudleyIntegrand ε (linearLocalizedBallImage n d δ x) ≤
      ENNReal.ofReal (Real.sqrt (d * Real.log (1 + 2 * δ / ε))) := fun ε hε =>
    dudleyIntegrand_linearLocalizedBall_le hn hd x hε.1 hδ hinj
  -- The logarithmic majorant is integrable on (0, 2δ]
  have hDδ : 2 * δ ≤ 2 * δ := le_refl _
  have hint := Real.integrableOn_sqrt_nat_mul_log_one_add_two_mul_div (d := d) hδ hDδ
  -- Bound the lintegral
  have hlt : ∫⁻ ε in Set.Ioc (0 : ℝ) (2*δ),
      dudleyIntegrand ε (linearLocalizedBallImage n d δ x) < ⊤ := by
    calc ∫⁻ ε in Set.Ioc (0 : ℝ) (2*δ), dudleyIntegrand ε (linearLocalizedBallImage n d δ x)
        ≤ ∫⁻ ε in Set.Ioc (0 : ℝ) (2*δ),
            ENNReal.ofReal (Real.sqrt (d * Real.log (1 + 2 * δ / ε))) := by
          apply MeasureTheory.setLIntegral_mono
          · exact (ENNReal.measurable_ofReal.comp (Real.measurable_sqrt_nat_mul_log_one_add_div d (2*δ)))
          · intro ε hε
            exact hbound_dudley ε hε
      _ = ENNReal.ofReal (∫ ε in Set.Ioc (0 : ℝ) (2*δ),
            Real.sqrt (d * Real.log (1 + 2 * δ / ε))) := by
          rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint]
          exact MeasureTheory.ae_of_all _ (fun _ => Real.sqrt_nonneg _)
      _ < ⊤ := ENNReal.ofReal_lt_top
  exact ne_top_of_lt hlt

/-! ### Rank-based Entropy Bounds

For a nonempty sample and positive localization radius, these bounds use the positive
design rank `designMatrixRank x` as the effective dimension. -/

/-- The metric entropy of the linear localized ball is bounded by r * log(1 + 2δ/ε)
    where r = designMatrixRank x. This follows from the covering number bound N(ε, s) ≤ (1 + 2δ/ε)^r. -/
lemma metricEntropy_linearLocalizedBall_rank_le (hn : 0 < n)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hr : 0 < designMatrixRank x) :
    metricEntropy ε (linearLocalizedBallImage n d δ x) ≤
    (designMatrixRank x) * Real.log (1 + 2 * δ / ε) := by
  -- Step 1: Get bounds on the covering number
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hε_scaled : 0 < ε * Real.sqrt n := mul_pos hε hsqrt_pos
  have hδ_nonneg : 0 ≤ δ := le_of_lt hδ
  -- Step 2: Use linearCoveringNumber_le_euclideanBall_rank
  have hcov_lin := linearCoveringNumber_le_euclideanBall_rank (s := ε) (δ := δ) hn x hr
  -- Step 3: Get the Euclidean ball covering number bound (need Nonempty Fin r)
  have hball_bound := @coveringNumber_euclideanBall_le (Fin (designMatrixRank x)) _
    (Fin.pos_iff_nonempty.mp hr) (δ * Real.sqrt n) (ε * Real.sqrt n)
    (mul_nonneg hδ_nonneg (le_of_lt hsqrt_pos)) hε_scaled
  -- Step 4: The RHS simplifies because (δ√n)/(ε√n) = δ/ε
  have h_simp : 1 + 2 * (δ * Real.sqrt n) / (ε * Real.sqrt n) = 1 + 2 * δ / ε := by
    have hsqrt_ne : Real.sqrt n ≠ 0 := ne_of_gt hsqrt_pos
    field_simp
  simp only [Fintype.card_fin] at hball_bound
  rw [h_simp] at hball_bound
  -- Step 5: Extract natural numbers from covering numbers and apply log bound
  unfold metricEntropy linearCoveringNumber at *
  have htb : TotallyBounded (linearLocalizedBallImage n d δ x) :=
    linearLocalizedBallImage_totallyBounded hn x δ
  have hfin : coveringNumber ε (linearLocalizedBallImage n d δ x) < ⊤ :=
    coveringNumber_lt_top_of_totallyBounded hε htb
  -- Get the natural number value
  split
  · -- Case: coveringNumber = ⊤ (contradicts hfin)
    rename_i heq
    rw [heq] at hfin
    exact absurd rfl (ne_of_lt hfin)
  · rename_i m hm
    -- m = coveringNumber ε (linearLocalizedBallImage)
    -- Need to show: metricEntropyOfNat m ≤ r * log(1 + 2δ/ε)
    -- The covering number of euclideanBall is finite
    have htb_ball : TotallyBounded (euclideanBall (δ * Real.sqrt n) : Set (EuclideanSpace ℝ (Fin (designMatrixRank x)))) :=
      euclideanBall_totallyBounded _
    have hfin_ball : coveringNumber (ε * Real.sqrt n) (euclideanBall (δ * Real.sqrt n) : Set (EuclideanSpace ℝ (Fin (designMatrixRank x)))) < ⊤ :=
      coveringNumber_lt_top_of_totallyBounded hε_scaled htb_ball
    have hne_ball : coveringNumber (ε * Real.sqrt n) (euclideanBall (δ * Real.sqrt n) : Set (EuclideanSpace ℝ (Fin (designMatrixRank x)))) ≠ ⊤ :=
      ne_top_of_lt hfin_ball
    -- Extract natural number from ball covering number
    let m_ball := (coveringNumber (ε * Real.sqrt n) (euclideanBall (δ * Real.sqrt n) : Set (EuclideanSpace ℝ (Fin (designMatrixRank x))))).untop hne_ball
    have hm_ball_eq : coveringNumber (ε * Real.sqrt n) (euclideanBall (δ * Real.sqrt n) : Set (EuclideanSpace ℝ (Fin (designMatrixRank x)))) = m_ball :=
      (WithTop.coe_untop _ hne_ball).symm
    -- m ≤ m_ball (using that euclideanBall = Metric.closedBall 0)
    have hm_le_ball : m ≤ m_ball := by
      rw [hm, hm_ball_eq] at hcov_lin
      exact WithTop.coe_le_coe.mp hcov_lin
    -- m_ball ≤ (1 + 2δ/ε)^r from hball_bound
    have hball_le : (m_ball : ℝ) ≤ (1 + 2 * δ / ε) ^ (designMatrixRank x) := by
      convert hball_bound using 2
    -- m ≤ (1 + 2δ/ε)^r
    have hm_le : (m : ℝ) ≤ (1 + 2 * δ / ε) ^ (designMatrixRank x) := le_trans (Nat.cast_le.mpr hm_le_ball) hball_le
    -- Use metricEntropyOfNat_le_log
    have hN_pos : 1 < (1 + 2 * δ / ε) ^ (designMatrixRank x) := by
      have hbase : 1 < 1 + 2 * δ / ε := by
        have : 0 < 2 * δ / ε := by positivity
        linarith
      have hr_ne : designMatrixRank x ≠ 0 := Nat.pos_iff_ne_zero.mp hr
      exact one_lt_pow₀ hbase hr_ne
    calc metricEntropyOfNat m
        ≤ Real.log ((1 + 2 * δ / ε) ^ (designMatrixRank x)) := metricEntropyOfNat_le_log hN_pos hm_le
      _ = (designMatrixRank x) * Real.log (1 + 2 * δ / ε) := by rw [Real.log_pow]

/-- The square root entropy bound using rank. -/
lemma sqrtEntropy_linearLocalizedBall_rank_le (hn : 0 < n)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hr : 0 < designMatrixRank x) :
    sqrtEntropy ε (linearLocalizedBallImage n d δ x) ≤
    Real.sqrt ((designMatrixRank x) * Real.log (1 + 2 * δ / ε)) := by
  unfold sqrtEntropy
  apply Real.sqrt_le_sqrt
  exact metricEntropy_linearLocalizedBall_rank_le hn x hε hδ hr

/-- The dudleyIntegrand bound using rank. -/
lemma dudleyIntegrand_linearLocalizedBall_rank_le (hn : 0 < n)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hr : 0 < designMatrixRank x) :
    dudleyIntegrand ε (linearLocalizedBallImage n d δ x) ≤
    ENNReal.ofReal (Real.sqrt ((designMatrixRank x) * Real.log (1 + 2 * δ / ε))) := by
  unfold dudleyIntegrand
  apply ENNReal.ofReal_le_ofReal
  exact sqrtEntropy_linearLocalizedBall_rank_le hn x hε hδ hr

/-- For a nonempty sample, positive localization radius δ, and positive design rank r,
    the entropy integral up to 2δ is strictly less than 4δ√r. -/
theorem linearEntropyIntegral_rank_le (hn : 0 < n)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) {δ : ℝ} (hδ : 0 < δ)
    (hr : 0 < designMatrixRank x) :
    linearEntropyIntegral n d δ (2*δ) x < 4 * δ * Real.sqrt (designMatrixRank x) := by
  have hD : 0 < 2 * δ := by linarith
  have hDδ : 2 * δ ≤ 2 * δ := le_refl _
  -- Step 1: Apply linearEntropyIntegral_le_explicit analog
  have h1 : linearEntropyIntegral n d δ (2*δ) x ≤
      ∫ ε in Set.Ioc 0 (2*δ), Real.sqrt ((designMatrixRank x) * Real.log (1 + 2 * δ / ε)) := by
    unfold linearEntropyIntegral entropyIntegral entropyIntegralENNReal
    have hbound : ∀ ε ∈ Set.Ioc (0 : ℝ) (2*δ),
        dudleyIntegrand ε (linearLocalizedBallImage n d δ x) ≤
        ENNReal.ofReal (Real.sqrt ((designMatrixRank x) * Real.log (1 + 2 * δ / ε))) := fun ε hε =>
      dudleyIntegrand_linearLocalizedBall_rank_le hn x hε.1 hδ hr
    have hnn : ∀ ε ∈ Set.Ioc (0 : ℝ) (2*δ), 0 ≤ Real.sqrt ((designMatrixRank x) * Real.log (1 + 2 * δ / ε)) :=
      fun _ _ => Real.sqrt_nonneg _
    have hmeas : Measurable (fun ε : ℝ => ENNReal.ofReal (Real.sqrt ((designMatrixRank x) * Real.log (1 + 2 * δ / ε)))) := by
      apply ENNReal.measurable_ofReal.comp
      apply Measurable.sqrt
      apply Measurable.mul measurable_const
      apply Real.measurable_log.comp
      apply Measurable.add measurable_const
      apply Measurable.div measurable_const measurable_id
    have hmono : ∫⁻ ε in Set.Ioc (0 : ℝ) (2*δ), dudleyIntegrand ε (linearLocalizedBallImage n d δ x) ≤
        ∫⁻ ε in Set.Ioc (0 : ℝ) (2*δ), ENNReal.ofReal (Real.sqrt ((designMatrixRank x) * Real.log (1 + 2 * δ / ε))) := by
      apply MeasureTheory.setLIntegral_mono hmeas
      intro ε hε
      exact hbound ε hε
    have hint : MeasureTheory.IntegrableOn
        (fun ε => Real.sqrt ((designMatrixRank x) * Real.log (1 + 2 * δ / ε))) (Set.Ioc 0 (2*δ)) :=
      Real.integrableOn_sqrt_nat_mul_log_one_add_two_mul_div (d := designMatrixRank x) hδ hDδ
    apply ENNReal.toReal_le_of_le_ofReal
    · apply MeasureTheory.setIntegral_nonneg measurableSet_Ioc
      intro ε hε
      exact hnn ε hε
    calc (∫⁻ ε in Set.Ioc (0 : ℝ) (2*δ), dudleyIntegrand ε (linearLocalizedBallImage n d δ x))
        ≤ ∫⁻ ε in Set.Ioc (0 : ℝ) (2*δ), ENNReal.ofReal (Real.sqrt ((designMatrixRank x) * Real.log (1 + 2 * δ / ε))) := hmono
      _ = ENNReal.ofReal (∫ ε in Set.Ioc (0 : ℝ) (2*δ), Real.sqrt ((designMatrixRank x) * Real.log (1 + 2 * δ / ε))) := by
          rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal]
          · exact hint
          · apply MeasureTheory.ae_of_all
            intro ε
            exact Real.sqrt_nonneg _
  -- Step 2: Convert set integral to interval integral and simplify
  have h2 : ∫ ε in Set.Ioc 0 (2*δ), Real.sqrt ((designMatrixRank x) * Real.log (1 + 2 * δ / ε)) =
      ∫ ε in (0 : ℝ)..(2*δ), Real.sqrt ((designMatrixRank x) * Real.log (1 + 2 * δ / ε)) := by
    rw [intervalIntegral.integral_of_le (by linarith : (0 : ℝ) ≤ 2 * δ)]
  -- Step 3: Change of variables ε = 2δu
  have h3 : ∫ ε in (0 : ℝ)..(2*δ), Real.sqrt ((designMatrixRank x) * Real.log (1 + 2 * δ / ε)) =
      (2*δ) * ∫ u in (0 : ℝ)..1, Real.sqrt ((designMatrixRank x) * Real.log (1 + 2 * δ / ((2*δ) * u))) := by
    have := @intervalIntegral.mul_integral_comp_mul_left 0 1
        (fun ε => Real.sqrt ((designMatrixRank x) * Real.log (1 + 2 * δ / ε))) (2*δ)
    simp only [mul_zero, mul_one] at this
    exact this.symm
  -- Step 4: Helper lemma for simplification 2δ/(2δu) = 1/u for u > 0
  have h4 : ∀ u ∈ Set.Ioo (0 : ℝ) 1, (fun u => Real.sqrt ((designMatrixRank x) * Real.log (1 + 2 * δ / ((2*δ) * u)))) u =
      (fun u => Real.sqrt ((designMatrixRank x) * Real.log (1 + 1 / u))) u := by
    intro u ⟨hu_pos, _⟩
    have h2δ_ne : (2 : ℝ) * δ ≠ 0 := by linarith
    simp only
    congr 2
    rw [div_mul_eq_div_div, div_self h2δ_ne, one_div]
  have h4' : ∫ u in (0 : ℝ)..1, Real.sqrt ((designMatrixRank x) * Real.log (1 + 2 * δ / ((2*δ) * u))) =
      ∫ u in (0 : ℝ)..1, Real.sqrt ((designMatrixRank x) * Real.log (1 + 1 / u)) := by
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioc
    intro u hu
    cases' (lt_or_eq_of_le hu.2) with h h
    · -- Case u < 1: use h4
      exact h4 u ⟨hu.1, h⟩
    · -- Case u = 1: prove directly that both sides equal √(r * log 2)
      subst h
      simp only [mul_one, div_one]
      have h2δ_ne : (2 : ℝ) * δ ≠ 0 := by linarith
      rw [div_self h2δ_ne]
  -- Step 5: Bound log(1+1/u) ≤ log(1+2/u)
  have h5 : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      Real.sqrt ((designMatrixRank x) * Real.log (1 + 1 / u)) ≤
      Real.sqrt ((designMatrixRank x) * Real.log (1 + 2 / u)) := by
    intro u ⟨hu_pos, hu_lt⟩
    apply Real.sqrt_le_sqrt
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg (designMatrixRank x))
    apply Real.log_le_log
    · have : 0 < 1 / u := by positivity
      linarith
    · have h1 : 1 / u ≤ 2 / u := by
        apply div_le_div_of_nonneg_right _ (le_of_lt hu_pos)
        norm_num
      linarith
  -- Step 6: Apply the strict unit-interval bound by 2
  have h6 : ∫ u in (0 : ℝ)..1, Real.sqrt ((designMatrixRank x) * Real.log (1 + 2 / u)) =
      Real.sqrt (designMatrixRank x) * ∫ u in (0 : ℝ)..1, Real.sqrt (Real.log (1 + 2 / u)) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro u _
    show Real.sqrt ((designMatrixRank x) * Real.log (1 + 2 / u)) =
        Real.sqrt (designMatrixRank x) * Real.sqrt (Real.log (1 + 2 / u))
    rw [Real.sqrt_mul (Nat.cast_nonneg (designMatrixRank x))]
  have h7 : ∫ u in (0 : ℝ)..1, Real.sqrt (Real.log (1 + 2 / u)) < 2 :=
    intervalIntegral.integral_sqrt_log_one_add_two_div_lt_two
  -- Step 7: Bound ∫ √(r·log(1+1/u)) ≤ ∫ √(r·log(1+2/u)) = √r · ∫ √(log(1+2/u))
  have h5_bound : ∫ u in (0 : ℝ)..1, Real.sqrt ((designMatrixRank x) * Real.log (1 + 1 / u)) ≤
      ∫ u in (0 : ℝ)..1, Real.sqrt ((designMatrixRank x) * Real.log (1 + 2 / u)) := by
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    apply MeasureTheory.setIntegral_mono_on
    · -- Integrability of √(r·log(1+1/u)) on (0,1]
      rw [integrableOn_Ioc_iff_integrableOn_Ioo]
      apply MeasureTheory.Integrable.mono' (Real.integrableOn_sqrt_nat_mul_log_bound_Ioo (designMatrixRank x))
      · exact (Real.measurable_sqrt_nat_mul_log_one_add_div (designMatrixRank x) 1).aestronglyMeasurable
      · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioo] with u hu
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
        calc Real.sqrt ((designMatrixRank x) * Real.log (1 + 1 / u))
            ≤ Real.sqrt ((designMatrixRank x) * Real.log (1 + 2 / u)) := h5 u hu
          _ ≤ Real.sqrt (designMatrixRank x) * (Real.sqrt (Real.log 3) + Real.sqrt (-Real.log u)) := by
              rw [Real.sqrt_mul (Nat.cast_nonneg (designMatrixRank x))]
              exact mul_le_mul_of_nonneg_left (Real.sqrt_log_one_add_two_div_le hu)
                (Real.sqrt_nonneg (designMatrixRank x))
    · -- Integrability of √(r·log(1+2/u)) on (0,1]
      rw [integrableOn_Ioc_iff_integrableOn_Ioo]
      apply MeasureTheory.Integrable.mono' (Real.integrableOn_sqrt_nat_mul_log_bound_Ioo (designMatrixRank x))
      · exact (Real.measurable_sqrt_nat_mul_log_one_add_div (designMatrixRank x) 2).aestronglyMeasurable
      · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioo] with u hu
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
            Real.sqrt_mul (Nat.cast_nonneg (designMatrixRank x))]
        exact mul_le_mul_of_nonneg_left (Real.sqrt_log_one_add_two_div_le hu)
            (Real.sqrt_nonneg (designMatrixRank x))
    · exact measurableSet_Ioc
    · intro u hu
      cases' (lt_or_eq_of_le hu.2) with h h
      · -- Case u < 1: use h5
        exact h5 u ⟨hu.1, h⟩
      · -- Case u = 1: prove directly √(r * log 2) ≤ √(r * log 3)
        subst h
        simp only [div_one]
        norm_num only
        apply Real.sqrt_le_sqrt
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg (designMatrixRank x))
        apply Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≤ 3)
  -- Combine all the bounds
  calc linearEntropyIntegral n d δ (2*δ) x
      ≤ ∫ ε in Set.Ioc 0 (2*δ), Real.sqrt ((designMatrixRank x) * Real.log (1 + 2 * δ / ε)) := h1
    _ = ∫ ε in (0 : ℝ)..(2*δ), Real.sqrt ((designMatrixRank x) * Real.log (1 + 2 * δ / ε)) := h2
    _ = (2*δ) * ∫ u in (0 : ℝ)..1, Real.sqrt ((designMatrixRank x) * Real.log (1 + 2 * δ / ((2*δ) * u))) := h3
    _ = (2*δ) * ∫ u in (0 : ℝ)..1, Real.sqrt ((designMatrixRank x) * Real.log (1 + 1 / u)) := by rw [h4']
    _ ≤ (2*δ) * ∫ u in (0 : ℝ)..1, Real.sqrt ((designMatrixRank x) * Real.log (1 + 2 / u)) := by
        apply mul_le_mul_of_nonneg_left h5_bound (by linarith)
    _ = (2*δ) * (Real.sqrt (designMatrixRank x) * ∫ u in (0 : ℝ)..1, Real.sqrt (Real.log (1 + 2 / u))) := by rw [h6]
    _ < (2*δ) * (Real.sqrt (designMatrixRank x) * 2) := by
        apply mul_lt_mul_of_pos_left _ hD
        apply mul_lt_mul_of_pos_left h7 (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hr))
    _ = 4 * δ * Real.sqrt (designMatrixRank x) := by ring

/-- For a nonempty sample, positive localization radius, and positive design rank,
the extended nonnegative entropy integral up to 2δ is finite. -/
lemma linearEntropyIntegralENNReal_rank_ne_top (hn : 0 < n)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) {δ : ℝ} (hδ : 0 < δ)
    (hr : 0 < designMatrixRank x) :
    entropyIntegralENNReal (linearLocalizedBallImage n d δ x) (2*δ) ≠ ⊤ := by
  have hbound_dudley : ∀ ε ∈ Set.Ioc (0 : ℝ) (2*δ),
      dudleyIntegrand ε (linearLocalizedBallImage n d δ x) ≤
      ENNReal.ofReal (Real.sqrt ((designMatrixRank x) * Real.log (1 + 2 * δ / ε))) := fun ε hε =>
    dudleyIntegrand_linearLocalizedBall_rank_le hn x hε.1 hδ hr
  have hDδ : 2 * δ ≤ 2 * δ := le_refl _
  have hint := Real.integrableOn_sqrt_nat_mul_log_one_add_two_mul_div (d := designMatrixRank x) hδ hDδ
  have hlt : ∫⁻ ε in Set.Ioc (0 : ℝ) (2*δ),
      dudleyIntegrand ε (linearLocalizedBallImage n d δ x) < ⊤ := by
    calc ∫⁻ ε in Set.Ioc (0 : ℝ) (2*δ), dudleyIntegrand ε (linearLocalizedBallImage n d δ x)
        ≤ ∫⁻ ε in Set.Ioc (0 : ℝ) (2*δ),
            ENNReal.ofReal (Real.sqrt ((designMatrixRank x) * Real.log (1 + 2 * δ / ε))) := by
          apply MeasureTheory.setLIntegral_mono
          · exact (ENNReal.measurable_ofReal.comp (Real.measurable_sqrt_nat_mul_log_one_add_div (designMatrixRank x) (2*δ)))
          · intro ε hε
            exact hbound_dudley ε hε
      _ = ENNReal.ofReal (∫ ε in Set.Ioc (0 : ℝ) (2*δ),
            Real.sqrt ((designMatrixRank x) * Real.log (1 + 2 * δ / ε))) := by
          rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint]
          exact MeasureTheory.ae_of_all _ (fun _ => Real.sqrt_nonneg _)
      _ < ⊤ := ENNReal.ofReal_lt_top
  exact ne_top_of_lt hlt

end LeastSquares
