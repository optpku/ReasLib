/-
Copyright (c) 2026 Yuanhe Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, lean-stat-learning-theory, Yuanhe Zhang, Jason D. Lee, Fanghui Liu
Source: https://github.com/YuanheZ/lean-stat-learning-theory
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Gamma

/-!
# Logarithmic integral bounds

We evaluate the logarithmic moment of √(-log u) on the open unit interval and use it
to bound the integral of √(log(1 + 2/u)). The pointwise majorant also gives integrability.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace Real

/-- Upper bound: 1 + 2/u ≤ 3/u for u ∈ (0, 1] -/
private lemma one_add_two_div_le_three_div {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) :
    1 + 2 / u ≤ 3 / u := by
  have hu_ne : u ≠ 0 := ne_of_gt hu0
  have h1 : 1 ≤ 1 / u := by
    rw [one_le_div hu0]
    exact hu1
  have h3 : 3 / u = 1 / u + 2 / u := by field_simp; ring
  rw [h3]
  linarith

/-- log(1 + 2/u) ≤ log 3 + log(1/u) for u ∈ (0, 1] -/
private lemma log_one_add_two_div_le {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) :
    Real.log (1 + 2 / u) ≤ Real.log 3 + Real.log (1 / u) := by
  have h1u_pos : 0 < 1 / u := div_pos one_pos hu0
  have h12u_pos : 0 < 1 + 2 / u := by
    have : 0 < 2 / u := div_pos (by norm_num) hu0
    linarith
  calc Real.log (1 + 2 / u)
      ≤ Real.log (3 / u) := by
        apply Real.log_le_log h12u_pos
        exact one_add_two_div_le_three_div hu0 hu1
      _ = Real.log 3 + Real.log (1 / u) := by
        rw [div_eq_mul_one_div 3 u, Real.log_mul (by norm_num) (ne_of_gt h1u_pos)]

/-- Pointwise bound: √(log(1 + 2/u)) ≤ √(log 3) + √(-log u) for u ∈ (0, 1) -/
lemma sqrt_log_one_add_two_div_le {u : ℝ} (hu : u ∈ Set.Ioo 0 1) :
    Real.sqrt (Real.log (1 + 2 / u)) ≤
    Real.sqrt (Real.log 3) + Real.sqrt (-Real.log u) := by
  have hlog_one_u : Real.log (1 / u) = -Real.log u := by
    rw [one_div, Real.log_inv]
  have h_log_bound := log_one_add_two_div_le hu.1 (le_of_lt hu.2)
  rw [hlog_one_u] at h_log_bound
  have hlog3_nonneg : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 3)
  have hneg_log_nonneg : 0 ≤ -Real.log u := by
    rw [neg_nonneg]
    exact Real.log_nonpos (le_of_lt hu.1) (le_of_lt hu.2)
  calc Real.sqrt (Real.log (1 + 2 / u))
      ≤ Real.sqrt (Real.log 3 + (-Real.log u)) := Real.sqrt_le_sqrt h_log_bound
    _ ≤ Real.sqrt (Real.log 3) + Real.sqrt (-Real.log u) := by
        simpa only [Real.sqrt_eq_rpow] using
          Real.rpow_add_le_add_rpow (p := 1 / 2) hlog3_nonneg hneg_log_nonneg
            (by norm_num) (by norm_num)

/-- For each natural d and real c, the function x ↦ √(d * log(1 + c/x))
is measurable on the real line. -/
lemma measurable_sqrt_nat_mul_log_one_add_div (d : ℕ) (c : ℝ) :
    Measurable (fun x : ℝ => Real.sqrt (d * Real.log (1 + c / x))) := by
  apply Measurable.sqrt
  apply Measurable.mul measurable_const
  apply Real.measurable_log.comp
  apply Measurable.add measurable_const
  apply Measurable.div measurable_const measurable_id

/-- For δ > 0 and ε ∈ (0, 1), log(1 + 2δ/ε) ≤ log(1 + 2δ) - log ε. -/
lemma log_one_add_two_mul_div_le {δ ε : ℝ} (hδ : 0 < δ)
    (hε_pos : 0 < ε) (hε_lt : ε < 1) :
    Real.log (1 + 2 * δ / ε) ≤ Real.log (1 + 2 * δ) - Real.log ε := by
  have h_ineq : 1 + 2 * δ / ε ≤ (1 + 2 * δ) / ε := by
    rw [add_div]
    have h1 : 1 ≤ 1 / ε := by rw [one_le_div hε_pos]; linarith
    linarith
  have h12δ_pos : 0 < 1 + 2 * δ := by linarith
  calc Real.log (1 + 2 * δ / ε)
      ≤ Real.log ((1 + 2 * δ) / ε) := by
        apply Real.log_le_log (by positivity) h_ineq
      _ = Real.log (1 + 2 * δ) - Real.log ε := by
        rw [Real.log_div (ne_of_gt h12δ_pos) (ne_of_gt hε_pos)]

/-- The integral ∫₀^∞ t^(1/2) * e^(-t) dt = Γ(3/2) = √π/2.
This is a direct consequence of the Gamma function integral representation. -/
private lemma integral_rpow_half_mul_exp_neg_Ioi :
    ∫ t in Set.Ioi (0 : ℝ), t ^ ((2 : ℝ)⁻¹) * Real.exp (-t) =
    Real.sqrt Real.pi / 2 := by
  have h := integral_rpow_mul_exp_neg_rpow (p := 1) (q := 1/2) (by norm_num : (0 : ℝ) < 1)
      (by norm_num : (-1 : ℝ) < 1/2)
  simp only [Real.rpow_one, one_div] at h
  -- The integral equals 1⁻¹ * Γ((1/2 + 1)/1) = Γ(3/2) = √π/2
  have heq : ∫ t in Set.Ioi (0 : ℝ), t ^ ((2 : ℝ)⁻¹) * Real.exp (-t) =
             ∫ x in Set.Ioi (0 : ℝ), x ^ ((2 : ℝ)⁻¹) * Real.exp (-x) := rfl
  rw [heq, h]
  have h3 : ((2 : ℝ)⁻¹ + 1) / 1 = 3/2 := by norm_num
  have hGamma : Real.Gamma (3 / 2) = Real.sqrt Real.pi / 2 := by
    rw [show (3 : ℝ) / 2 = ↑(0 : ℕ) + 1 + 1 / 2 by norm_num]
    simpa using Real.Gamma_nat_add_one_add_half 0
  rw [h3, hGamma]
  simp

/-- Integral equivalence: ∫ √t * e^(-t) dt = ∫ t^(1/2) * e^(-t) dt -/
private lemma integral_sqrt_mul_exp_neg_eq_rpow :
    ∫ t in Set.Ioi (0 : ℝ), Real.sqrt t * Real.exp (-t) =
    ∫ t in Set.Ioi (0 : ℝ), t ^ ((2 : ℝ)⁻¹) * Real.exp (-t) := by
  congr 1
  ext t
  rw [Real.sqrt_eq_rpow, one_div]

/-- The integral ∫_{Ioi 0} √t * e^{-t} dt equals √π/2 -/
private lemma integral_sqrt_mul_exp_neg_Ioi :
    ∫ t in Set.Ioi (0 : ℝ), Real.sqrt t * Real.exp (-t) = Real.sqrt Real.pi / 2 := by
  rw [integral_sqrt_mul_exp_neg_eq_rpow]
  exact integral_rpow_half_mul_exp_neg_Ioi

/-- The integral ∫_{Ioo 0 1} √(-log u) du = √π/2.
This follows from the substitution t = -log u via change of variables. -/
lemma integral_sqrt_neg_log_Ioo :
    ∫ u in Set.Ioo (0 : ℝ) 1, Real.sqrt (-Real.log u) =
    Real.sqrt Real.pi / 2 := by
  -- Use change of variables with f(t) = exp(-t) mapping Ioi 0 → Ioo 0 1
  -- f'(t) = -exp(-t), |f'(t)| = exp(-t)
  -- The formula: ∫_{image f s} g(u) du = ∫_s |f'(t)| * g(f(t)) dt
  have h_image : Set.image (fun t => Real.exp (-t)) (Set.Ioi 0) = Set.Ioo 0 1 := by
    ext u
    simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Ioo]
    constructor
    · rintro ⟨t, ht, rfl⟩
      constructor
      · exact Real.exp_pos _
      · rw [Real.exp_lt_one_iff]
        linarith
    · intro ⟨hu_pos, hu_lt⟩
      use -Real.log u
      constructor
      · rw [neg_pos, Real.log_neg_iff hu_pos]
        exact hu_lt
      · rw [neg_neg, Real.exp_log hu_pos]
  rw [← h_image]
  -- Now apply change of variables
  have hmeas : MeasurableSet (Set.Ioi (0 : ℝ)) := measurableSet_Ioi
  have hderiv : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt (fun t => Real.exp (-t))
      (-Real.exp (-x)) (Set.Ioi 0) x := by
    intro x _
    have : HasDerivAt (fun t => Real.exp (-t)) (-Real.exp (-x)) x := by
      simpa [mul_comm] using (hasDerivAt_neg x).exp
    exact this.hasDerivWithinAt
  have hinj : Set.InjOn (fun t => Real.exp (-t)) (Set.Ioi 0) := by
    intro x hx y hy hxy
    simp only at hxy
    have := Real.exp_injective hxy
    linarith
  rw [MeasureTheory.integral_image_eq_integral_abs_deriv_smul hmeas
      (fun x hx => hderiv x hx) hinj (fun u => Real.sqrt (-Real.log u))]
  -- Now simplify the RHS
  have h_eq : ∀ t ∈ Set.Ioi (0 : ℝ), |-(Real.exp (-t))| • Real.sqrt (-Real.log (Real.exp (-t))) =
      Real.sqrt t * Real.exp (-t) := by
    intro t ht
    simp only [abs_neg, abs_of_pos (Real.exp_pos _), Real.log_exp, neg_neg]
    rw [smul_eq_mul, mul_comm]
  have h_int_eq : ∫ x in Set.Ioi (0 : ℝ), |-(Real.exp (-x))| • Real.sqrt (-Real.log (Real.exp (-x))) =
      ∫ t in Set.Ioi (0 : ℝ), Real.sqrt t * Real.exp (-t) := by
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
    exact h_eq
  rw [h_int_eq]
  exact integral_sqrt_mul_exp_neg_Ioi

/-- The logarithmic moment integrand √(-log u) is Lebesgue integrable on (0, 1).
The substitution u = exp(-t) gives the integrable Gamma density √t * exp(-t). -/
lemma integrableOn_sqrt_neg_log_Ioo :
    MeasureTheory.IntegrableOn (fun u => Real.sqrt (-Real.log u)) (Set.Ioo (0 : ℝ) 1) volume := by
  -- First establish the image relationship
  have h_image : Set.image (fun t => Real.exp (-t)) (Set.Ioi 0) = Set.Ioo 0 1 := by
    ext u
    simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Ioo]
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨Real.exp_pos _, by rw [Real.exp_lt_one_iff]; linarith⟩
    · intro ⟨hu_pos, hu_lt⟩
      exact ⟨-Real.log u, by rw [neg_pos, Real.log_neg_iff hu_pos]; exact hu_lt,
             by rw [neg_neg, Real.exp_log hu_pos]⟩
  rw [← h_image]
  rw [MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul
      measurableSet_Ioi
      (fun x _ => by
        have : HasDerivAt (fun t => Real.exp (-t)) (-Real.exp (-x)) x := by
          simpa [mul_comm] using (hasDerivAt_neg x).exp
        exact this.hasDerivWithinAt)
      (fun x _ y _ hxy => by
        have := Real.exp_injective hxy
        linarith)]
  have h_eq : ∀ t ∈ Set.Ioi (0 : ℝ),
      |-(Real.exp (-t))| • Real.sqrt (-Real.log (Real.exp (-t))) =
      Real.sqrt t * Real.exp (-t) := by
    intro t _
    simp only [abs_neg, abs_of_pos (Real.exp_pos _), Real.log_exp, neg_neg, smul_eq_mul, mul_comm]
  have h_eq' : Set.EqOn (fun x => |-(Real.exp (-x))| • Real.sqrt (-Real.log (Real.exp (-x))))
      (fun t => Real.sqrt t * Real.exp (-t)) (Set.Ioi 0) := h_eq
  rw [MeasureTheory.integrableOn_congr_fun h_eq' measurableSet_Ioi]
  -- Use Gamma function integrability: exp(-x) * x^(s-1) is integrable on Ioi 0 for s > 0
  -- For s = 3/2, we get √x * exp(-x) is integrable
  have h_gamma := Real.GammaIntegral_convergent (by norm_num : (0 : ℝ) < 3/2)
  -- h_gamma says exp(-x) * x^(1/2) is integrable on Ioi 0
  have h_eq'' : Set.EqOn (fun t => Real.sqrt t * Real.exp (-t))
      (fun x => Real.exp (-x) * x ^ ((3 : ℝ)/2 - 1)) (Set.Ioi 0) := by
    intro t ht
    simp only [Set.mem_Ioi] at ht
    show Real.sqrt t * Real.exp (-t) = Real.exp (-t) * t ^ ((3 : ℝ)/2 - 1)
    have hsqrt : Real.sqrt t = t ^ ((2 : ℝ)⁻¹) := by rw [Real.sqrt_eq_rpow, one_div]
    have hexp : (3 : ℝ) / 2 - 1 = (2 : ℝ)⁻¹ := by norm_num
    rw [hsqrt, hexp, mul_comm]
  rw [MeasureTheory.integrableOn_congr_fun h_eq'' measurableSet_Ioi]
  exact h_gamma

/-- Integrability of √d * (√(log 3) + √(-log u)) on (0,1) -/
lemma integrableOn_sqrt_nat_mul_log_bound_Ioo (d : ℕ) :
    MeasureTheory.IntegrableOn
      (fun u => Real.sqrt d * (Real.sqrt (Real.log 3) + Real.sqrt (-Real.log u)))
      (Set.Ioo (0 : ℝ) 1) volume := by
  have h_Ioo_finite : volume (Set.Ioo (0 : ℝ) 1) ≠ ⊤ := by
    rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
  have h_const_int : MeasureTheory.IntegrableOn
      (fun _ : ℝ => Real.sqrt d * Real.sqrt (Real.log 3))
      (Set.Ioo (0 : ℝ) 1) volume :=
    MeasureTheory.integrableOn_const h_Ioo_finite
  have h_sqrt_int : MeasureTheory.IntegrableOn
      (fun u => Real.sqrt d * Real.sqrt (-Real.log u)) (Set.Ioo (0 : ℝ) 1) volume := by
    apply MeasureTheory.Integrable.const_mul
    exact integrableOn_sqrt_neg_log_Ioo
  simp_rw [mul_add]
  exact MeasureTheory.Integrable.add h_const_int h_sqrt_int

/-- The function u ↦ √(log(1 + 2/u)) is Lebesgue integrable on (0, 1), where it is
dominated by √(log 3) + √(-log u). -/
theorem integrableOn_sqrt_log_one_add_two_div_Ioo :
    IntegrableOn (fun u : ℝ => Real.sqrt (Real.log (1 + 2 / u))) (Set.Ioo 0 1) volume := by
  have hmajorant : IntegrableOn (fun u : ℝ => Real.sqrt (Real.log 3) + Real.sqrt (-Real.log u))
      (Set.Ioo 0 1) volume := by
    simpa using integrableOn_sqrt_nat_mul_log_bound_Ioo 1
  apply MeasureTheory.Integrable.mono' hmajorant
  · simpa using (measurable_sqrt_nat_mul_log_one_add_div 1 2).aestronglyMeasurable
  · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioo] with u hu
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact sqrt_log_one_add_two_div_le hu

/-- Numerical bound: √(log 3) + √π/2 < 2 -/
private lemma sqrt_log_three_add_sqrt_pi_div_two_lt_two :
    Real.sqrt (Real.log 3) + Real.sqrt Real.pi / 2 < 2 := by
  -- The certified bounds log 3 < 1.1 and π < 3.15 give √(log 3) < 1.05
  -- and √π / 2 < 0.89.
  have hlog3_lt : Real.log 3 < 1.1 := by linarith [Real.log_three_lt_d9]
  have hsqrt_log3 : Real.sqrt (Real.log 3) < 1.05 := by
    have hlog3_nonneg : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 3)
    have h1 : Real.log 3 < 1.05 ^ 2 := by
      calc Real.log 3 < 1.1 := hlog3_lt
        _ < 1.1025 := by norm_num
        _ = 1.05 ^ 2 := by norm_num
    have h2 := Real.sqrt_lt_sqrt hlog3_nonneg h1
    simp only [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.05)] at h2
    exact h2
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  have hsqrt_pi : Real.sqrt Real.pi < 1.78 := by
    have hpi_nonneg : 0 ≤ Real.pi := le_of_lt Real.pi_pos
    have h1 : Real.pi < 1.78 ^ 2 := by
      calc Real.pi < 3.15 := hpi_lt
        _ < 3.1684 := by norm_num
        _ = 1.78 ^ 2 := by norm_num
    have h2 := Real.sqrt_lt_sqrt hpi_nonneg h1
    simp only [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.78)] at h2
    exact h2
  calc Real.sqrt (Real.log 3) + Real.sqrt Real.pi / 2
      < 1.05 + 1.78 / 2 := by linarith
      _ = 1.05 + 0.89 := by norm_num
      _ = 1.94 := by norm_num
      _ < 2 := by norm_num

/-- For natural `d`, positive `δ`, and `D ≤ 2 * δ`, the profile
`ε ↦ √(d * log(1 + 2 * δ / ε))` is integrable on `(0, D]`. Near zero it is
dominated by a constant plus a multiple of the integrable function `ε ↦ √(-log ε)`.
On `(1, D]` a constant suffices. -/
lemma integrableOn_sqrt_nat_mul_log_one_add_two_mul_div {d : ℕ} {δ D : ℝ} (hδ : 0 < δ) (hDδ : D ≤ 2 * δ) :
    MeasureTheory.IntegrableOn
      (fun ε => Real.sqrt (d * Real.log (1 + 2 * δ / ε))) (Set.Ioc 0 D) := by
  -- Handle degenerate case D ≤ 0
  by_cases hD_pos : 0 < D
  case neg =>
    push Not at hD_pos
    have hempty : Set.Ioc 0 D = ∅ := Set.Ioc_eq_empty (not_lt.mpr hD_pos)
    rw [hempty]
    exact MeasureTheory.integrableOn_empty
  case pos =>
    -- Split into cases based on whether D ≤ 1
    by_cases hD_le_one : D ≤ 1
    · -- Case D ≤ 1: bound by √d * (√(log(1+2δ)) + √(-log u)), which is integrable
      rw [integrableOn_Ioc_iff_integrableOn_Ioo]
      -- The constant part and √(-log u) part are both integrable on (0, D]
      have hlog_1_2d_nonneg : 0 ≤ Real.log (1 + 2 * δ) := Real.log_nonneg (by linarith)
      have hfin : volume (Set.Ioo 0 D) ≠ ⊤ := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
      have hint_const : MeasureTheory.IntegrableOn
          (fun _ : ℝ => Real.sqrt d * Real.sqrt (Real.log (1 + 2 * δ)))
          (Set.Ioo 0 D) volume :=
        MeasureTheory.integrableOn_const hfin
      have hint_sqrt : MeasureTheory.IntegrableOn
          (fun u => Real.sqrt d * Real.sqrt (-Real.log u)) (Set.Ioo 0 D) volume := by
        apply MeasureTheory.IntegrableOn.mono_set _ (Set.Ioo_subset_Ioo_right hD_le_one)
        exact (MeasureTheory.Integrable.const_mul Real.integrableOn_sqrt_neg_log_Ioo (Real.sqrt d))
      have hint_sum : MeasureTheory.IntegrableOn
          (fun u => Real.sqrt d * (Real.sqrt (Real.log (1 + 2 * δ)) + Real.sqrt (-Real.log u)))
          (Set.Ioo 0 D) volume := by
        simp_rw [mul_add]
        exact MeasureTheory.Integrable.add hint_const hint_sqrt
      apply MeasureTheory.Integrable.mono' hint_sum
      · exact (Real.measurable_sqrt_nat_mul_log_one_add_div d (2 * δ)).aestronglyMeasurable
      · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioo] with u hu
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
            Real.sqrt_mul (Nat.cast_nonneg d)]
        apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg d)
        have hu_pos : 0 < u := hu.1
        have hu_lt : u < D := hu.2
        have hu_lt_one : u < 1 := lt_of_lt_of_le hu_lt hD_le_one
        have hlog_bound : Real.log (1 + 2 * δ / u) ≤ Real.log (1 + 2 * δ) + (-Real.log u) := by
          simpa only [sub_eq_add_neg] using Real.log_one_add_two_mul_div_le hδ hu_pos hu_lt_one
        have hneg_log_nonneg : 0 ≤ -Real.log u := by
          rw [neg_nonneg]; exact Real.log_nonpos (le_of_lt hu_pos) (le_of_lt hu_lt_one)
        calc Real.sqrt (Real.log (1 + 2 * δ / u))
            ≤ Real.sqrt (Real.log (1 + 2 * δ) + (-Real.log u)) := Real.sqrt_le_sqrt hlog_bound
          _ ≤ Real.sqrt (Real.log (1 + 2 * δ)) + Real.sqrt (-Real.log u) := by
            simpa only [Real.sqrt_eq_rpow] using
              Real.rpow_add_le_add_rpow (p := 1 / 2) hlog_1_2d_nonneg hneg_log_nonneg
                (by norm_num) (by norm_num)
    · -- Case D > 1: Split into (0, 1] and (1, D]
      push Not at hD_le_one
      rw [← Set.Ioc_union_Ioc_eq_Ioc (by linarith : (0 : ℝ) ≤ 1) (le_of_lt hD_le_one)]
      apply MeasureTheory.IntegrableOn.union
      · -- (0, 1]: same bound as D ≤ 1 case
        rw [integrableOn_Ioc_iff_integrableOn_Ioo]
        have hlog_1_2d_nonneg : 0 ≤ Real.log (1 + 2 * δ) := Real.log_nonneg (by linarith)
        have hfin : volume (Set.Ioo (0:ℝ) 1) ≠ ⊤ := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
        have hint_const : MeasureTheory.IntegrableOn
            (fun _ : ℝ => Real.sqrt d * Real.sqrt (Real.log (1 + 2 * δ)))
            (Set.Ioo 0 1) volume :=
          MeasureTheory.integrableOn_const hfin
        have hint_sqrt : MeasureTheory.IntegrableOn
            (fun u => Real.sqrt d * Real.sqrt (-Real.log u)) (Set.Ioo 0 1) volume :=
          (MeasureTheory.Integrable.const_mul Real.integrableOn_sqrt_neg_log_Ioo (Real.sqrt d))
        have hint_sum : MeasureTheory.IntegrableOn
            (fun u => Real.sqrt d * (Real.sqrt (Real.log (1 + 2 * δ)) + Real.sqrt (-Real.log u)))
            (Set.Ioo 0 1) volume := by
          simp_rw [mul_add]
          exact MeasureTheory.Integrable.add hint_const hint_sqrt
        apply MeasureTheory.Integrable.mono' hint_sum
        · exact (Real.measurable_sqrt_nat_mul_log_one_add_div d (2 * δ)).aestronglyMeasurable
        · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioo] with u hu
          rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
              Real.sqrt_mul (Nat.cast_nonneg d)]
          apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg d)
          have hu_pos : 0 < u := hu.1
          have hu_lt : u < 1 := hu.2
          have hlog_bound : Real.log (1 + 2 * δ / u) ≤ Real.log (1 + 2 * δ) + (-Real.log u) := by
            simpa only [sub_eq_add_neg] using Real.log_one_add_two_mul_div_le hδ hu_pos hu_lt
          have hneg_log_nonneg : 0 ≤ -Real.log u := by
            rw [neg_nonneg]; exact Real.log_nonpos (le_of_lt hu_pos) (le_of_lt hu_lt)
          calc Real.sqrt (Real.log (1 + 2 * δ / u))
              ≤ Real.sqrt (Real.log (1 + 2 * δ) + (-Real.log u)) := Real.sqrt_le_sqrt hlog_bound
            _ ≤ Real.sqrt (Real.log (1 + 2 * δ)) + Real.sqrt (-Real.log u) := by
              simpa only [Real.sqrt_eq_rpow] using
                Real.rpow_add_le_add_rpow (p := 1 / 2) hlog_1_2d_nonneg hneg_log_nonneg
                  (by norm_num) (by norm_num)
      · -- (1, D]: bounded by constant √(d * log(1 + 2δ))
        have hD_finite : volume (Set.Ioc 1 D) ≠ ⊤ := by
          rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
        have hint_const : MeasureTheory.IntegrableOn
            (fun _ : ℝ => Real.sqrt (d * Real.log (1 + 2 * δ)))
            (Set.Ioc 1 D) volume :=
          MeasureTheory.integrableOn_const hD_finite
        apply MeasureTheory.Integrable.mono' hint_const
        · exact (Real.measurable_sqrt_nat_mul_log_one_add_div d (2 * δ)).aestronglyMeasurable
        · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with u hu
          rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
          have hu_ge : 1 ≤ u := le_of_lt hu.1
          have h_term_pos : 0 < 1 + 2 * δ / u := by
            have : 0 < 2 * δ / u := div_pos (by linarith) (lt_of_lt_of_le (by linarith : (0:ℝ) < 1) hu_ge)
            linarith
          apply Real.sqrt_le_sqrt
          apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg d)
          apply Real.log_le_log h_term_pos
          have : 2 * δ / u ≤ 2 * δ := div_le_self (by linarith) hu_ge
          linarith

end Real

namespace intervalIntegral

/-- The integral constant bound: ∫₀¹ √(log(1 + 2/u)) du ≤ √(log 3) + √π/2.

The proof follows the standard analysis argument:
1. For u ∈ (0,1]: 1 + 2/u ≤ 3/u, so log(1+2/u) ≤ log 3 + log(1/u)
2. Using √(a+b) ≤ √a + √b: √(log(1+2/u)) ≤ √(log 3) + √(log(1/u))
3. Integrating: ∫₀¹ √(log 3) du = √(log 3)
4. Via substitution t = -log u: ∫₀¹ √(log(1/u)) du = ∫₀^∞ √t e^{-t} dt = Γ(3/2) = √π/2

-/
theorem integral_sqrt_log_one_add_two_div_le :
    ∫ u in (0 : ℝ)..1, Real.sqrt (Real.log (1 + 2 / u)) ≤
    Real.sqrt (Real.log 3) + Real.sqrt Real.pi / 2 := by
  -- Convert interval integral to set integral over Ioc 0 1
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  -- Ioc 0 1 has the same integral as Ioo 0 1 for Lebesgue measure
  have h_Ioc_eq_Ioo : ∫ u in Set.Ioc (0 : ℝ) 1, Real.sqrt (Real.log (1 + 2 / u)) =
      ∫ u in Set.Ioo (0 : ℝ) 1, Real.sqrt (Real.log (1 + 2 / u)) :=
    MeasureTheory.integral_Ioc_eq_integral_Ioo
  rw [h_Ioc_eq_Ioo]
  have h_Ioo_finite : volume (Set.Ioo (0 : ℝ) 1) ≠ ⊤ := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_ne_top
  have h_const_int : MeasureTheory.IntegrableOn
      (fun _ : ℝ => Real.sqrt (Real.log 3)) (Set.Ioo (0 : ℝ) 1) volume :=
    MeasureTheory.integrableOn_const h_Ioo_finite
  have h_rhs_int : MeasureTheory.IntegrableOn
      (fun u => Real.sqrt (Real.log 3) + Real.sqrt (-Real.log u)) (Set.Ioo (0 : ℝ) 1) volume :=
    MeasureTheory.Integrable.add h_const_int Real.integrableOn_sqrt_neg_log_Ioo
  have h_le : ∫ u in Set.Ioo (0 : ℝ) 1, Real.sqrt (Real.log (1 + 2 / u)) ≤
      ∫ u in Set.Ioo (0 : ℝ) 1, (Real.sqrt (Real.log 3) + Real.sqrt (-Real.log u)) := by
    apply MeasureTheory.setIntegral_mono_on
      Real.integrableOn_sqrt_log_one_add_two_div_Ioo h_rhs_int measurableSet_Ioo
    intro u hu
    exact Real.sqrt_log_one_add_two_div_le hu
  -- Now split the integral on the RHS
  have h_split : ∫ u in Set.Ioo (0 : ℝ) 1, (Real.sqrt (Real.log 3) + Real.sqrt (-Real.log u)) =
      (∫ u in Set.Ioo (0 : ℝ) 1, Real.sqrt (Real.log 3)) +
      ∫ u in Set.Ioo (0 : ℝ) 1, Real.sqrt (-Real.log u) :=
    MeasureTheory.integral_add h_const_int Real.integrableOn_sqrt_neg_log_Ioo
  -- Evaluate the first integral: ∫ √(log 3) du over Ioo 0 1 = √(log 3) * measure(Ioo 0 1) = √(log 3)
  have h_const : ∫ u in Set.Ioo (0 : ℝ) 1, Real.sqrt (Real.log 3) = Real.sqrt (Real.log 3) := by
    rw [MeasureTheory.setIntegral_const]
    -- Need to show: volume.real (Set.Ioo 0 1) • √(log 3) = √(log 3)
    -- This is: (volume (Set.Ioo 0 1)).toReal • √(log 3) = √(log 3)
    have h_meas_real : volume.real (Set.Ioo (0 : ℝ) 1) = 1 := by
      simp only [MeasureTheory.Measure.real, Real.volume_Ioo]
      rw [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 - 0)]
      norm_num
    rw [h_meas_real, one_smul]
  -- Combine the results
  calc ∫ u in Set.Ioo (0 : ℝ) 1, Real.sqrt (Real.log (1 + 2 / u))
      ≤ ∫ u in Set.Ioo (0 : ℝ) 1, (Real.sqrt (Real.log 3) + Real.sqrt (-Real.log u)) := h_le
      _ = (∫ u in Set.Ioo (0 : ℝ) 1, Real.sqrt (Real.log 3)) +
          ∫ u in Set.Ioo (0 : ℝ) 1, Real.sqrt (-Real.log u) := h_split
      _ = Real.sqrt (Real.log 3) + ∫ u in Set.Ioo (0 : ℝ) 1, Real.sqrt (-Real.log u) := by
          rw [h_const]
      _ = Real.sqrt (Real.log 3) + Real.sqrt Real.pi / 2 := by
          rw [Real.integral_sqrt_neg_log_Ioo]

/-- The integral of √(log(1 + 2/u)) from zero to one is strictly less than 2. -/
theorem integral_sqrt_log_one_add_two_div_lt_two :
    ∫ u in (0 : ℝ)..1, Real.sqrt (Real.log (1 + 2 / u)) < 2 := by
  calc ∫ u in (0 : ℝ)..1, Real.sqrt (Real.log (1 + 2 / u))
      ≤ Real.sqrt (Real.log 3) + Real.sqrt Real.pi / 2 := integral_sqrt_log_one_add_two_div_le
      _ < 2 := Real.sqrt_log_three_add_sqrt_pi_div_two_lt_two

end intervalIntegral
