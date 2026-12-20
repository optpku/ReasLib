/-
Copyright (c) 2026 Yuanhe Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, lean-stat-learning-theory, Yuanhe Zhang, Jason D. Lee, Fanghui Liu
Source: https://github.com/YuanheZ/lean-stat-learning-theory
-/
import ReasLib.StatisticalLearning.GaussianPoincare.EfronSteinApp
import ReasLib.Analysis.Calculus.Taylor
import ReasLib.Analysis.Calculus.ContDiff.SupportBounds

/-!
# Taylor Expansion Analysis for Rademacher Sum Variance Bounds

This file formalizes the Taylor expansion analysis that refines the Efron-Stein
variance bound for smooth compactly supported functions composed with normalized
Rademacher sums.

## Main results

* `aPlusProd_sub_aMinusProd`: The difference `a⁺ - a⁻ = 2/√n` is constant.
* `sq_deviation_sum`: `(a⁺ - Sₙ)² + (a⁻ - Sₙ)² = 4/n` for Rademacher variables.
* `deriv2_bounded_of_compactlySupported`: A compactly supported `C²` function has a nonnegative global bound on `|f''|`.
* `taylor_diff_abs_bound`: The Taylor expansion bound on `|f(a⁺) - f(a⁻)|`.
* `variance_rademacherSum_taylor_bound`: The refined variance bound using Taylor's theorem, `Var(f(Sₙ)) ≤ E[f'(Sₙ)²] + (4K/√n)E[|f'(Sₙ)|] + 4K²/n`.

-/

noncomputable section

open MeasureTheory ProbabilityTheory Real Filter Set Function
open scoped ENNReal Topology

namespace TaylorBound

-- Use definitions from EfronSteinApp
open EfronSteinApp RademacherApprox

variable (n : ℕ) [NeZero n]

/-! ### Properties of a⁺ and a⁻ -/

/-- The difference `a⁺ - a⁻ = 2/√n` is constant (independent of x). -/
theorem aPlusProd_sub_aMinusProd (x : RademacherSpace n) :
    aPlusProd n 0 x - aMinusProd n 0 x = 2 / Real.sqrt n := by
  unfold aPlusProd aMinusProd
  ring

/-- For a Rademacher variable (taking values ±1), the sum of squared deviations
    `(a⁺ - Sₙ)² + (a⁻ - Sₙ)² = 4/n`. -/
theorem sq_deviation_sum (x : RademacherSpace n) (hx : x 0 = 1 ∨ x 0 = -1) :
    (aPlusProd n 0 x - rademacherSumProd n x)^2 +
    (aMinusProd n 0 x - rademacherSumProd n x)^2 = 4 / n := by
  unfold aPlusProd aMinusProd
  simp only [add_sub_cancel_left, sub_sub_cancel_left]
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hsqrt : Real.sqrt n ≠ 0 := Real.sqrt_ne_zero'.mpr hn_pos
  have hsqrt_sq : (Real.sqrt n)^2 = n := Real.sq_sqrt (le_of_lt hn_pos)
  rcases hx with h | h
  · -- x 0 = 1
    simp only [h, sub_self, zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    field_simp
    rw [hsqrt_sq]
    ring
  · -- x 0 = -1
    simp only [h, sub_neg_eq_add, one_add_one_eq_two, add_neg_cancel, zero_div]
    field_simp
    rw [hsqrt_sq]
    ring

/-- Almost everywhere version: the sum of squared deviations equals 4/n. -/
theorem sq_deviation_sum_ae :
    ∀ᵐ x ∂(rademacherProductMeasure n),
    (aPlusProd n 0 x - rademacherSumProd n x)^2 +
    (aMinusProd n 0 x - rademacherSumProd n x)^2 = 4 / n := by
  filter_upwards [coord_values_ae n 0] with x hx
  exact sq_deviation_sum n x hx

/-! ### Boundedness of Second Derivative -/

/-- The second derivative of a compactly supported `C²` function is continuous and has
compact support, so its absolute value admits a nonnegative global bound. -/
theorem deriv2_bounded_of_compactlySupported {f : ℝ → ℝ} (hf : CompactlySupportedSmooth f) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x : ℝ, |deriv (deriv f) x| ≤ K := by
  obtain ⟨K, hK, hbound⟩ :=
    hf.2.exists_norm_iteratedFDeriv_le (n := 2) (show ContDiff ℝ (2 : ℕ) f from hf.1)
  have hsecond : iteratedDeriv 2 f = deriv (deriv f) := by
    change iteratedDeriv (1 + 1) f = _
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  refine ⟨K, hK, fun x ↦ ?_⟩
  simpa only [norm_iteratedFDeriv_eq_norm_iteratedDeriv, hsecond, Real.norm_eq_abs]
    using hbound x

/-- A chosen nonnegative global bound on the absolute second derivative of a
compactly supported `C²` function. -/
def secondDerivBound (f : ℝ → ℝ) (hf : CompactlySupportedSmooth f) : ℝ :=
  (deriv2_bounded_of_compactlySupported hf).choose

/-- The chosen bound on the second derivative is nonnegative. -/
lemma secondDerivBound_nonneg {f : ℝ → ℝ} (hf : CompactlySupportedSmooth f) :
    0 ≤ secondDerivBound f hf :=
  (deriv2_bounded_of_compactlySupported hf).choose_spec.1

/-- The absolute second derivative at every real point is at most the chosen bound. -/
lemma secondDerivBound_spec {f : ℝ → ℝ} (hf : CompactlySupportedSmooth f) (x : ℝ) :
    |deriv (deriv f) x| ≤ secondDerivBound f hf :=
  (deriv2_bounded_of_compactlySupported hf).choose_spec.2 x

/-! ### The derivative of a compactly supported C² function -/

/-- The derivative of a C² function is continuous. -/
lemma deriv_continuous_of_compactlySupported {f : ℝ → ℝ} (hf : CompactlySupportedSmooth f) :
    Continuous (deriv f) := by
  have : ContDiff ℝ 1 (deriv f) := hf.1.iterate_deriv' 1 1
  exact this.continuous

/-- The derivative of a C² compactly supported function is bounded. -/
theorem deriv_bounded_of_compactlySupported {f : ℝ → ℝ} (hf : CompactlySupportedSmooth f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, |deriv f x| ≤ C := by
  have hsmooth : ContDiff ℝ 1 f := hf.1.of_le (by norm_num)
  obtain ⟨C, hC, hbound⟩ := hf.2.exists_norm_fderiv_le hsmooth
  refine ⟨C, hC, fun x ↦ ?_⟩
  rw [← Real.norm_eq_abs, norm_deriv_eq_norm_fderiv]
  exact hbound x

/-- A chosen nonnegative global bound on the absolute first derivative of a
compactly supported `C²` function. -/
def firstDerivBound (f : ℝ → ℝ) (hf : CompactlySupportedSmooth f) : ℝ :=
  (deriv_bounded_of_compactlySupported hf).choose

/-- The chosen bound on the first derivative is nonnegative. -/
lemma firstDerivBound_nonneg {f : ℝ → ℝ} (hf : CompactlySupportedSmooth f) :
    0 ≤ firstDerivBound f hf :=
  (deriv_bounded_of_compactlySupported hf).choose_spec.1

/-- The absolute first derivative at every real point is at most the chosen bound. -/
lemma firstDerivBound_spec {f : ℝ → ℝ} (hf : CompactlySupportedSmooth f) (x : ℝ) :
    |deriv f x| ≤ firstDerivBound f hf :=
  (deriv_bounded_of_compactlySupported hf).choose_spec.2 x

/-- The derivative of a C² function is differentiable. -/
lemma deriv_differentiable_of_contDiff2 {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    Differentiable ℝ (deriv f) :=
  hf.differentiable_deriv_two

/-! ### Forced-sign difference bounds -/

/-- If the zeroth coordinate is a sign, the absolute difference of the two forced-sign
evaluations is bounded by `(2/√n)|f'(Sₙ)| + 4K/n`, where `K` bounds `|f''|`. -/
theorem taylor_diff_abs_bound {f : ℝ → ℝ} (hf : CompactlySupportedSmooth f)
    (x : RademacherSpace n) (hx : x 0 = 1 ∨ x 0 = -1) :
    |f (aPlusProd n 0 x) - f (aMinusProd n 0 x)| ≤
    2 / Real.sqrt n * |deriv f (rademacherSumProd n x)| +
    4 * secondDerivBound f hf / n := by
  let S := rademacherSumProd n x
  let K := secondDerivBound f hf
  let d := 2 / Real.sqrt n
  have hd : 0 ≤ d := div_nonneg (by norm_num) (Real.sqrt_nonneg _)
  have hK : 0 ≤ K := secondDerivBound_nonneg hf
  have hsqrt_sq : (Real.sqrt n)^2 = n := Real.sq_sqrt (Nat.cast_nonneg n)
  have hspacing : aPlusProd n 0 x - aMinusProd n 0 x = d :=
    aPlusProd_sub_aMinusProd n x
  have hbound (b : ℝ) (hb : |b - S| = d) :
      |f b - f S| ≤ d * |deriv f S| + 4 * K / n := by
    have hsquare : (b - S)^2 = d^2 := by rw [← hb, sq_abs]
    have hrem := abs_taylor_order_one_remainder_le hf.1 K (secondDerivBound_spec hf) S b
    calc
      |f b - f S| =
          |deriv f S * (b - S) + (f b - f S - deriv f S * (b - S))| := by
        congr 1
        ring
      _ ≤ |deriv f S * (b - S)| + |f b - f S - deriv f S * (b - S)| :=
        abs_add_le _ _
      _ ≤ d * |deriv f S| + K / 2 * d^2 := by
        rw [abs_mul, hb, mul_comm |deriv f S| d, ← hsquare]
        exact add_le_add_right hrem _
      _ = d * |deriv f S| + 2 * K / n := by
        simp only [d, div_pow, hsqrt_sq]
        ring
      _ ≤ d * |deriv f S| + 4 * K / n := by
        apply add_le_add_right
        exact div_le_div_of_nonneg_right (by linarith only [hK]) (Nat.cast_nonneg n)
  rcases hx with hx | hx
  · have hplus : aPlusProd n 0 x = S := by simp [aPlusProd, hx, S]
    have hminus : |aMinusProd n 0 x - S| = d := by
      rw [abs_sub_comm, ← hplus, hspacing, abs_of_nonneg hd]
    rw [hplus, abs_sub_comm]
    exact hbound _ hminus
  · have hminus : aMinusProd n 0 x = S := by simp [aMinusProd, hx, S]
    have hplus : |aPlusProd n 0 x - S| = d := by
      rw [← hminus, hspacing, abs_of_nonneg hd]
    rw [hminus]
    exact hbound _ hplus

/-- The absolute difference of the forced-sign evaluations is at most `2C/√n`,
where `C` is the chosen global bound on the absolute first derivative. -/
theorem taylor_diff_abs_bound_simple {f : ℝ → ℝ} (hf : CompactlySupportedSmooth f)
    (x : RademacherSpace n) :
    |f (aPlusProd n 0 x) - f (aMinusProd n 0 x)| ≤
    2 * firstDerivBound f hf / Real.sqrt n := by
  let aplus := aPlusProd n 0 x
  let aminus := aMinusProd n 0 x
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hdiff : aplus - aminus = 2 / Real.sqrt n := aPlusProd_sub_aMinusProd n x
  have hdiff_f := hf.1.differentiable two_ne_zero

  by_cases heq : aplus = aminus
  · -- aplus = aminus case (edge case)
    simp only [aplus, aminus] at heq
    rw [heq, sub_self, abs_zero]
    apply div_nonneg
    apply mul_nonneg (by norm_num) (firstDerivBound_nonneg hf)
    exact le_of_lt hsqrt_pos
  · -- General case: use MVT
    have hlt_correct : aminus < aplus := by
      have h2pos : (0 : ℝ) < 2 / Real.sqrt n := div_pos (by norm_num) hsqrt_pos
      linarith [hdiff.symm ▸ h2pos]
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_deriv_eq_slope f hlt_correct
      hdiff_f.continuous.continuousOn (hdiff_f.differentiableOn.mono Ioo_subset_Icc_self)
    have heq_diff : f aplus - f aminus = deriv f ξ * (aplus - aminus) := by
      have h := hξ_eq
      have hne : aplus - aminus ≠ 0 := sub_ne_zero.mpr heq
      field_simp at h ⊢
      linarith

    calc |f aplus - f aminus|
        = |deriv f ξ * (aplus - aminus)| := by rw [heq_diff]
      _ = |deriv f ξ| * |aplus - aminus| := abs_mul _ _
      _ = |deriv f ξ| * (2 / Real.sqrt n) := by
          rw [hdiff, abs_of_pos (div_pos (by norm_num) hsqrt_pos)]
      _ ≤ firstDerivBound f hf * (2 / Real.sqrt n) := by
          apply mul_le_mul_of_nonneg_right (firstDerivBound_spec hf ξ)
          apply div_nonneg (by norm_num) (le_of_lt hsqrt_pos)
      _ = 2 * firstDerivBound f hf / Real.sqrt n := by ring

/-! ### The Final Variance Bound (Simplified Version) -/

/-- Integrability of the derivative squared. -/
lemma integrable_deriv_sq (n : ℕ) {f : ℝ → ℝ} (hf : CompactlySupportedSmooth f) :
    Integrable (fun x : RademacherSpace n => (deriv f (rademacherSumProd n x))^2)
      (rademacherProductMeasure n) := by
  have hcont := deriv_continuous_of_compactlySupported hf
  apply integrable_sq_of_bounded (C := firstDerivBound f hf)
  · exact hcont.aestronglyMeasurable.comp_aemeasurable
      (measurable_rademacherSumProd n).aemeasurable
  · exact firstDerivBound_nonneg hf
  · filter_upwards with x
    simpa only [Real.norm_eq_abs] using firstDerivBound_spec hf (rademacherSumProd n x)

/-- Integrability of the absolute value of the derivative. -/
lemma integrable_deriv_abs (n : ℕ) {f : ℝ → ℝ} (hf : CompactlySupportedSmooth f) :
    Integrable (fun x : RademacherSpace n => |deriv f (rademacherSumProd n x)|)
      (rademacherProductMeasure n) := by
  have hcont := deriv_continuous_of_compactlySupported hf
  apply Integrable.abs
  refine Integrable.of_bound
    (hcont.aestronglyMeasurable.comp_aemeasurable
      (measurable_rademacherSumProd n).aemeasurable)
    (firstDerivBound f hf) (ae_of_all _ fun x ↦ ?_)
  simpa only [Real.norm_eq_abs] using firstDerivBound_spec hf (rademacherSumProd n x)

/-- For a compactly supported `C²` function, the variance of `f(Sₙ)` is at most
`C²`, where `C` is the chosen global bound on the absolute first derivative. -/
theorem variance_rademacherSum_simple_bound {f : ℝ → ℝ} (hf : CompactlySupportedSmooth f) :
    variance (fun x : RademacherSpace n => f (rademacherSumProd n x)) (rademacherProductMeasure n) ≤
    (firstDerivBound f hf)^2 := by
  let C' := firstDerivBound f hf
  let μ := rademacherProductMeasure n
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hsqrt_sq : (Real.sqrt n)^2 = n := Real.sq_sqrt (le_of_lt hn_pos)

  -- Start with the Efron-Stein bound
  have hES := variance_rademacherSum_efronStein n f hf

  calc variance (fun x => f (rademacherSumProd n x)) μ
      ≤ (n : ℝ) / 4 * ∫ x, (f (aPlusProd n 0 x) - f (aMinusProd n 0 x))^2 ∂μ := hES
    _ ≤ (n : ℝ) / 4 * ∫ _, (2 * C' / Real.sqrt n)^2 ∂μ := by
        apply mul_le_mul_of_nonneg_left _ (div_nonneg (Nat.cast_nonneg n) (by norm_num))
        apply integral_mono_ae
        · -- Integrability of LHS
          obtain ⟨C, hC⟩ := hf.bounded
          apply integrable_sq_of_bounded (C := 2 * C)
          · apply AEStronglyMeasurable.sub
            · exact hf.continuous.aestronglyMeasurable.comp_aemeasurable
                ((measurable_rademacherSumProd n).add
                  ((measurable_const.sub (measurable_pi_apply 0)).div measurable_const)).aemeasurable
            · exact hf.continuous.aestronglyMeasurable.comp_aemeasurable
                ((measurable_rademacherSumProd n).sub
                  ((measurable_const.add (measurable_pi_apply 0)).div measurable_const)).aemeasurable
          · linarith [hC 0, norm_nonneg (f 0)]
          · filter_upwards with x
            calc ‖f (aPlusProd n 0 x) - f (aMinusProd n 0 x)‖
                ≤ ‖f (aPlusProd n 0 x)‖ + ‖f (aMinusProd n 0 x)‖ := norm_sub_le _ _
              _ ≤ C + C := add_le_add (hC _) (hC _)
              _ = 2 * C := by ring
        · exact integrable_const _
        · filter_upwards with x
          have h := taylor_diff_abs_bound_simple n hf x
          have h_nonneg : (0 : ℝ) ≤ |f (aPlusProd n 0 x) - f (aMinusProd n 0 x)| := abs_nonneg _
          have h_bound : |f (aPlusProd n 0 x) - f (aMinusProd n 0 x)| ≤ 2 * C' / Real.sqrt n := h
          calc (f (aPlusProd n 0 x) - f (aMinusProd n 0 x))^2
              = |f (aPlusProd n 0 x) - f (aMinusProd n 0 x)|^2 := (sq_abs _).symm
            _ ≤ (2 * C' / Real.sqrt n)^2 := by
                apply sq_le_sq' _ h_bound
                linarith [h_nonneg]
    _ = (n : ℝ) / 4 * ((2 * C')^2 / n) := by
        rw [integral_const]
        have hμ_real_univ : μ.real univ = 1 := by
          rw [Measure.real_def, measure_univ, ENNReal.toReal_one]
        simp only [smul_eq_mul, hμ_real_univ, one_mul, div_pow, hsqrt_sq]
    _ = C'^2 := by field_simp; ring

/-- For a compactly supported `C²` function, the variance of `f(Sₙ)` is at most
`E[f'(Sₙ)²] + (4K/√n) E[|f'(Sₙ)|] + 4K²/n`, where `Sₙ` is the normalized
Rademacher sum and `K` is the chosen global bound on the absolute second derivative. -/
theorem variance_rademacherSum_taylor_bound {f : ℝ → ℝ} (hf : CompactlySupportedSmooth f) :
    variance (fun x : RademacherSpace n => f (rademacherSumProd n x)) (rademacherProductMeasure n) ≤
    ∫ x, (deriv f (rademacherSumProd n x))^2 ∂(rademacherProductMeasure n) +
    4 * secondDerivBound f hf / Real.sqrt n *
      ∫ x, |deriv f (rademacherSumProd n x)| ∂(rademacherProductMeasure n) +
    4 * (secondDerivBound f hf)^2 / n := by
  let K := secondDerivBound f hf
  let μ := rademacherProductMeasure n
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hsqrt_sq : (Real.sqrt n)^2 = n := Real.sq_sqrt (le_of_lt hn_pos)
  have hK_nonneg := secondDerivBound_nonneg hf

  -- Start with the Efron-Stein bound
  have hES := variance_rademacherSum_efronStein n f hf

  -- Use taylor_diff_abs_bound to bound the difference squared
  -- |f(a⁺) - f(a⁻)| ≤ (2/√n)|f'(S)| + 4K/n
  -- So (f(a⁺) - f(a⁻))² ≤ ((2/√n)|f'(S)| + 4K/n)²

  -- For any x with x 0 ∈ {1, -1}, we have the bound
  have hbound : ∀ᵐ x ∂μ, (f (aPlusProd n 0 x) - f (aMinusProd n 0 x))^2 ≤
      (2 / Real.sqrt n * |deriv f (rademacherSumProd n x)| + 4 * K / n)^2 := by
    have hae := coord_values_ae n 0
    filter_upwards [hae] with x hx
    have h := taylor_diff_abs_bound n hf x hx
    have h_nonneg : (0 : ℝ) ≤ |f (aPlusProd n 0 x) - f (aMinusProd n 0 x)| := abs_nonneg _
    calc (f (aPlusProd n 0 x) - f (aMinusProd n 0 x))^2
        = |f (aPlusProd n 0 x) - f (aMinusProd n 0 x)|^2 := (sq_abs _).symm
      _ ≤ (2 / Real.sqrt n * |deriv f (rademacherSumProd n x)| + 4 * K / n)^2 := by
          apply sq_le_sq' _ h
          linarith [h_nonneg]

  -- Bound the integral
  calc variance (fun x => f (rademacherSumProd n x)) μ
      ≤ (n : ℝ) / 4 * ∫ x, (f (aPlusProd n 0 x) - f (aMinusProd n 0 x))^2 ∂μ := hES
    _ ≤ (n : ℝ) / 4 * ∫ x, (2 / Real.sqrt n * |deriv f (rademacherSumProd n x)| + 4 * K / n)^2 ∂μ := by
        apply mul_le_mul_of_nonneg_left _ (div_nonneg (Nat.cast_nonneg n) (by norm_num))
        apply integral_mono_ae
        · -- Integrability of LHS
          obtain ⟨C, hC⟩ := hf.bounded
          apply integrable_sq_of_bounded (C := 2 * C)
          · apply AEStronglyMeasurable.sub
            · exact hf.continuous.aestronglyMeasurable.comp_aemeasurable
                ((measurable_rademacherSumProd n).add
                  ((measurable_const.sub (measurable_pi_apply 0)).div measurable_const)).aemeasurable
            · exact hf.continuous.aestronglyMeasurable.comp_aemeasurable
                ((measurable_rademacherSumProd n).sub
                  ((measurable_const.add (measurable_pi_apply 0)).div measurable_const)).aemeasurable
          · linarith [hC 0, norm_nonneg (f 0)]
          · filter_upwards with x
            calc ‖f (aPlusProd n 0 x) - f (aMinusProd n 0 x)‖
                ≤ ‖f (aPlusProd n 0 x)‖ + ‖f (aMinusProd n 0 x)‖ := norm_sub_le _ _
              _ ≤ C + C := add_le_add (hC _) (hC _)
              _ = 2 * C := by ring
        · -- Integrability of RHS: (a + b)² where a, b are bounded
          let C' := firstDerivBound f hf
          have hC' := firstDerivBound_spec hf
          have hC'_nonneg := firstDerivBound_nonneg hf
          apply integrable_sq_of_bounded (C := 2 * C' / Real.sqrt n + 4 * K / n)
          · apply AEStronglyMeasurable.add
            · apply AEStronglyMeasurable.mul aestronglyMeasurable_const
              exact (continuous_abs.comp (deriv_continuous_of_compactlySupported hf)).aestronglyMeasurable.comp_aemeasurable
                (measurable_rademacherSumProd n).aemeasurable
            · exact aestronglyMeasurable_const
          · apply add_nonneg
            · apply div_nonneg (mul_nonneg (by norm_num) hC'_nonneg) (le_of_lt hsqrt_pos)
            · apply div_nonneg (mul_nonneg (by norm_num) hK_nonneg) (Nat.cast_nonneg n)
          · filter_upwards with x
            have h1 : |deriv f (rademacherSumProd n x)| ≤ C' := hC' _
            calc ‖2 / Real.sqrt n * |deriv f (rademacherSumProd n x)| + 4 * K / n‖
                = |2 / Real.sqrt n * |deriv f (rademacherSumProd n x)| + 4 * K / n| := Real.norm_eq_abs _
              _ = 2 / Real.sqrt n * |deriv f (rademacherSumProd n x)| + 4 * K / n := by
                  apply abs_of_nonneg
                  apply add_nonneg
                  · apply mul_nonneg (div_nonneg (by norm_num) (le_of_lt hsqrt_pos)) (abs_nonneg _)
                  · apply div_nonneg (mul_nonneg (by norm_num) hK_nonneg) (Nat.cast_nonneg n)
              _ ≤ 2 / Real.sqrt n * C' + 4 * K / n := by
                  apply add_le_add
                  · apply mul_le_mul_of_nonneg_left h1 (div_nonneg (by norm_num) (le_of_lt hsqrt_pos))
                  · exact le_refl _
              _ = 2 * C' / Real.sqrt n + 4 * K / n := by ring
        · exact hbound
    _ = (n : ℝ) / 4 * ∫ x, (4 / n * (deriv f (rademacherSumProd n x))^2 +
          2 * (2 / Real.sqrt n) * |deriv f (rademacherSumProd n x)| * (4 * K / n) +
          (4 * K / n)^2) ∂μ := by
        congr 1
        apply integral_congr_ae
        filter_upwards with x
        have h_deriv_sq : |deriv f (rademacherSumProd n x)|^2 = (deriv f (rademacherSumProd n x))^2 :=
          sq_abs _
        have hsqrt_inv_sq : (Real.sqrt n)⁻¹ ^ 2 = (n : ℝ)⁻¹ := by
          rw [inv_pow, hsqrt_sq]
        ring_nf
        rw [← h_deriv_sq, hsqrt_inv_sq]
        ring
    _ = (n : ℝ) / 4 * (∫ x, 4 / n * (deriv f (rademacherSumProd n x))^2 ∂μ +
          ∫ x, 16 * K / (Real.sqrt n * n) * |deriv f (rademacherSumProd n x)| ∂μ +
          ∫ x, 16 * K^2 / n^2 ∂μ) := by
        congr 1
        rw [← integral_add, ← integral_add]
        · apply integral_congr_ae
          filter_upwards with x
          ring
        · apply Integrable.add
          · apply Integrable.const_mul (integrable_deriv_sq n hf)
          · apply Integrable.const_mul (integrable_deriv_abs n hf)
        · exact integrable_const _
        · apply Integrable.const_mul (integrable_deriv_sq n hf)
        · apply Integrable.const_mul (integrable_deriv_abs n hf)
    _ = (n : ℝ) / 4 * (4 / n * ∫ x, (deriv f (rademacherSumProd n x))^2 ∂μ +
          16 * K / (Real.sqrt n * n) * ∫ x, |deriv f (rademacherSumProd n x)| ∂μ +
          16 * K^2 / n^2) := by
        congr 1
        have h1 : ∫ x, 4 / ↑n * (deriv f (rademacherSumProd n x))^2 ∂μ =
            4 / ↑n * ∫ x, (deriv f (rademacherSumProd n x))^2 ∂μ := by
          simp_rw [← smul_eq_mul, MeasureTheory.integral_smul]
        have h2 : ∫ x, 16 * K / (Real.sqrt n * ↑n) * |deriv f (rademacherSumProd n x)| ∂μ =
            16 * K / (Real.sqrt n * ↑n) * ∫ x, |deriv f (rademacherSumProd n x)| ∂μ := by
          simp_rw [← smul_eq_mul, MeasureTheory.integral_smul]
        have h3 : ∫ (x : RademacherSpace n), 16 * K ^ 2 / ↑n ^ 2 ∂μ = 16 * K ^ 2 / ↑n ^ 2 := by
          rw [integral_const]
          simp [Measure.real_def, measure_univ, ENNReal.toReal_one]
        rw [h1, h2, h3]
    _ = ∫ x, (deriv f (rademacherSumProd n x))^2 ∂μ +
          4 * K / Real.sqrt n * ∫ x, |deriv f (rademacherSumProd n x)| ∂μ +
          4 * K^2 / n := by
        field_simp
        ring

end TaylorBound

end
