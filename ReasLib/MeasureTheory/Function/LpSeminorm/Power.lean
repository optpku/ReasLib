/-
Project repository: https://github.com/optpku/ReasLib
-/

/-
The two ENNReal lemmas on half powers adapt the proofs from DifferentialGeometry.
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

module

public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-! # Integral comparisons and power identities for the Lᵖ seminorm -/

public section

open scoped ENNReal NNReal

/-- Take the nonnegative square root of an extended-real bound, including at infinity. -/
lemma ENNReal.le_rpow_half_of_sq_le {x y : ℝ≥0∞} (h : x ^ 2 ≤ y) :
    x ≤ y ^ ((1 : ℝ) / 2) := by
  calc
    x = (x ^ 2) ^ ((1 : ℝ) / 2) := by
      rw [← ENNReal.rpow_natCast x 2, ← ENNReal.rpow_mul]
      norm_num
    _ ≤ y ^ ((1 : ℝ) / 2) := ENNReal.rpow_le_rpow h (by positivity)

lemma ENNReal.rpow_half_ofReal_eq_ofReal_sqrt {S : ℝ} (hS : 0 ≤ S) :
    (ENNReal.ofReal S) ^ ((1 : ℝ) / 2) = ENNReal.ofReal (Real.sqrt S) := by
  rw [Real.sqrt_eq_rpow, ENNReal.ofReal_rpow_of_nonneg hS (by positivity)]

/-- Remove a square in a nonnegative extended-real estimate before taking a real norm. -/
lemma ENNReal.le_ofReal_sqrt_of_sq_le {x : ℝ≥0∞} {S : ℝ}
    (hS : 0 ≤ S) (h : x ^ 2 ≤ ENNReal.ofReal S) :
    x ≤ ENNReal.ofReal (Real.sqrt S) := by
  rw [← ENNReal.pow_le_pow_left_iff (by decide : 2 ≠ 0),
    ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt hS]
  exact h

/-- Remove squares from a comparison of extended norms, including the infinite case. -/
lemma ENNReal.le_ofReal_sqrt_mul_of_sq_le {x y : ℝ≥0∞} {c : ℝ} (hc : 0 ≤ c)
    (h : x ^ 2 ≤ ENNReal.ofReal c * y ^ 2) :
    x ≤ ENNReal.ofReal (Real.sqrt c) * y := by
  rw [← ENNReal.pow_le_pow_left_iff (by decide : 2 ≠ 0), mul_pow,
    ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt hc]
  exact h

namespace MeasureTheory

variable {α ε E : Type*} {m : MeasurableSpace α} {μ : Measure α}
  [TopologicalSpace ε] [ENorm ε] [NormedAddCommGroup E]

/-- Compare two seminorms using a bound on their power integrals. The measures and
target spaces may differ, and neither integral has to be finite. -/
lemma eLpNorm_le_mul_of_lintegral_rpow_le_mul {β F : Type*} {mβ : MeasurableSpace β}
    {ν : Measure β} [TopologicalSpace F] [ENorm F] {p c : ℝ≥0∞}
    (hp : p ≠ 0) (ht : p ≠ ∞) {f : α → ε} {g : β → F}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g ν)
    (h : ∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂μ ≤ c * ∫⁻ y, ‖g y‖ₑ ^ p.toReal ∂ν) :
    eLpNorm f p μ ≤ c ^ (1 / p.toReal) * eLpNorm g p ν := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp ht hf,
    eLpNorm_eq_lintegral_rpow_enorm_toReal hp ht hg,
    ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ 1 / p.toReal)]
  exact ENNReal.rpow_le_rpow h (by positivity)

/-- Transfer a real power-integral comparison to Lᵖ across different spaces. -/
theorem MemLp.eLpNorm_le_mul_of_integral_rpow_le {β G : Type*} [MeasurableSpace β]
    [NormedAddCommGroup G] {ν : Measure β} {p C : ℝ} {f : α → E} {g : β → G}
    (hf : MemLp f (ENNReal.ofReal p) μ) (hg : MemLp g (ENNReal.ofReal p) ν)
    (hp : 0 < p) (hC : 0 ≤ C)
    (h : (∫ x, ‖f x‖ ^ p ∂μ) ≤ C * ∫ y, ‖g y‖ ^ p ∂ν) :
    eLpNorm f (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (C ^ p⁻¹) * eLpNorm g (ENNReal.ofReal p) ν := by
  have h₀ := (ENNReal.ofReal_pos.mpr hp).ne'
  rw [hf.eLpNorm_eq_integral_rpow_norm h₀ ENNReal.ofReal_ne_top,
    hg.eLpNorm_eq_integral_rpow_norm h₀ ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp.le,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hC _),
    ← Real.mul_rpow hC (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _)]
  exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow
    (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _) h (inv_nonneg.mpr hp.le))

/-- The integral formula for a positive real exponent, also at infinite norm. -/
lemma eLpNorm_ofReal_rpow_eq_lintegral {f : α → ε} {p : ℝ}
    (hp : 0 < p) (hf : AEStronglyMeasurable f μ) :
    eLpNorm f (ENNReal.ofReal p) μ ^ p = ∫⁻ x, ‖f x‖ₑ ^ p ∂μ := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top hf, ENNReal.toReal_ofReal hp.le, ← ENNReal.rpow_mul, one_div,
    inv_mul_cancel₀ hp.ne', ENNReal.rpow_one]

/-- The power identity with a natural exponent on both sides. -/
lemma eLpNorm_nat_pow {f : α → ε} {p : ℕ} (hp : p ≠ 0) (hf : AEStronglyMeasurable f μ) :
    eLpNorm f p μ ^ p = ∫⁻ x, ‖f x‖ₑ ^ p ∂μ := by
  simpa only [ENNReal.coe_natCast, NNReal.coe_natCast, ENNReal.rpow_natCast] using
    eLpNorm_nnreal_pow_eq_lintegral (p := (p : ℝ≥0)) (by exact_mod_cast hp) hf

/-- The square identity holds even when the integral is infinite. -/
lemma eLpNorm_two_pow_two {f : α → ε} (hf : AEStronglyMeasurable f μ) :
    eLpNorm f 2 μ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by
  simpa using eLpNorm_nat_pow (p := 2) (by decide) hf

lemma eLpNorm_two_le_iff_lintegral {β F : Type*} {mβ : MeasurableSpace β}
    {ν : Measure β} [TopologicalSpace F] [ENorm F]
    {f : α → ε} {g : β → F} (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g ν) :
    eLpNorm f 2 μ ≤ eLpNorm g 2 ν ↔ (∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ) ≤ ∫⁻ x, ‖g x‖ₑ ^ 2 ∂ν := by
  rw [← eLpNorm_two_pow_two hf, ← eLpNorm_two_pow_two hg,
    ENNReal.pow_le_pow_left_iff (by decide : 2 ≠ 0)]

lemma eLpNorm_two_pow_two_real {f : α → ℝ} (hf : AEStronglyMeasurable f μ) :
    eLpNorm f 2 μ ^ 2 = ∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂μ := by
  rw [eLpNorm_two_pow_two hf]
  exact lintegral_congr fun x => by
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]

/-- Integrate a finite collection of pointwise square bounds, allowing the majorants to
be integrated over a larger measure, for example over a whole chart. -/
lemma eLpNorm_two_sq_le_sum_lintegral {ι : Type*} [Fintype ι] {ν : Measure α}
    {f : α → E} {g : ι → α → ℝ} {C : ℝ} (hμ : μ ≤ ν) (hC : 0 ≤ C)
    (hf : AEStronglyMeasurable f μ) (hg : ∀ i, AEMeasurable (g i) μ)
    (h : ∀ᵐ x ∂μ, ‖f x‖ ^ 2 ≤ C * ∑ i, g i x) :
    eLpNorm f 2 μ ^ 2 ≤ ENNReal.ofReal C * ∑ i, ∫⁻ x, ENNReal.ofReal (g i x) ∂ν := by
  rw [eLpNorm_two_pow_two hf]
  calc
    _ ≤ ∫⁻ x, ENNReal.ofReal C * ∑ i, ENNReal.ofReal (g i x) ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [h] with x hx
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
      refine (ENNReal.ofReal_le_ofReal hx).trans ?_
      rw [ENNReal.ofReal_mul hC]
      refine mul_le_mul_of_nonneg_left ?_ zero_le
      apply (ENNReal.ofReal_le_of_le_toReal ?_)
      rw [ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top)]
      exact Finset.sum_le_sum fun i _ => by rw [ENNReal.toReal_ofReal']; exact le_max_left _ _
    _ ≤ _ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_finsetSum']
      · exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ =>
          lintegral_mono' hμ le_rfl) zero_le
      · exact fun i _ => (hg i).ennreal_ofReal

/-- An integrable quadratic majorant controls the L² seminorm. This also applies
when the function has not yet been shown to be square integrable. -/
lemma eLpNorm_two_le_of_sq_le_mul_integrable {f : α → E} {g : α → ℝ} {C : ℝ}
    (hf : AEStronglyMeasurable f μ) (hg : Integrable g μ)
    (hg₀ : ∀ᵐ x ∂μ, 0 ≤ g x) (hC : 0 ≤ C) (h : ∀ᵐ x ∂μ, ‖f x‖ ^ 2 ≤ C * g x) :
    eLpNorm f 2 μ ≤ ENNReal.ofReal (Real.sqrt C) *
      ENNReal.ofReal (Real.sqrt (∫ x, g x ∂μ)) := by
  rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← Real.sqrt_mul hC]
  apply ENNReal.le_ofReal_sqrt_of_sq_le (mul_nonneg hC (integral_nonneg_of_ae hg₀))
  rw [← eLpNorm_norm _ hf, eLpNorm_two_pow_two_real hf.norm, ← integral_const_mul,
    ofReal_integral_eq_lintegral_ofReal (hg.const_mul C) (hg₀.mono fun _ hx => mul_nonneg hC hx)]
  exact lintegral_mono_ae (h.mono fun _ hx => ENNReal.ofReal_le_ofReal hx)

lemma MemLp.eLpNorm_two_pow_two_eq_ofReal_integral_norm_sq {f : α → E} (hf : MemLp f 2 μ) :
    eLpNorm f 2 μ ^ 2 = ENNReal.ofReal (∫ x, ‖f x‖ ^ 2 ∂μ) := by
  rw [eLpNorm_two_pow_two hf.aestronglyMeasurable,
    ofReal_integral_eq_lintegral_ofReal (hf.integrable_norm_pow (p := 2) (by decide))
      (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
  exact lintegral_congr fun _ => by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

lemma MemLp.eLpNorm_two_pow_two_eq_ofReal_integral_sq {f : α → ℝ} (hf : MemLp f 2 μ) :
    eLpNorm f 2 μ ^ 2 = ENNReal.ofReal (∫ x, f x ^ 2 ∂μ) := by
  simpa only [Real.norm_eq_abs, sq_abs] using hf.eLpNorm_two_pow_two_eq_ofReal_integral_norm_sq

lemma MemLp.integral_norm_sq_eq_eLpNorm_toReal_sq {f : α → E} (hf : MemLp f 2 μ) :
    (∫ x, ‖f x‖ ^ 2 ∂μ) = (eLpNorm f 2 μ).toReal ^ 2 := by
  rw [← ENNReal.toReal_pow, hf.eLpNorm_two_pow_two_eq_ofReal_integral_norm_sq,
    ENNReal.toReal_ofReal (integral_nonneg fun _ => sq_nonneg _)]

lemma MemLp.integral_sq_eq_eLpNorm_toReal_sq {f : α → ℝ} (hf : MemLp f 2 μ) :
    (∫ x, f x ^ 2 ∂μ) = (eLpNorm f 2 μ).toReal ^ 2 := by
  simpa only [Real.norm_eq_abs, sq_abs] using hf.integral_norm_sq_eq_eLpNorm_toReal_sq

/-- An Lᑫ bound in terms of an L² norm gives a local energy estimate on
any set of finite measure. The set need not be measurable. -/
theorem MemLp.integral_norm_sq_restrict_le_of_eLpNorm_le
    {β F : Type*} [MeasurableSpace β] [NormedAddCommGroup F] {ν : Measure β}
    {q : ℝ≥0∞} {f : α → E} {g : β → F} {C : ℝ}
    (hg : MemLp g 2 ν) (hq : 2 ≤ q) (hC : 0 ≤ C)
    (h : eLpNorm f q μ ≤ ENNReal.ofReal C * eLpNorm g 2 ν)
    {s : Set α} (hs : μ s ≠ ∞) :
    (∫ x in s, ‖f x‖ ^ 2 ∂μ) ≤
      C ^ 2 * (∫ y, ‖g y‖ ^ 2 ∂ν) * μ.real s ^ (1 - 2 / q.toReal) := by
  let a := 1 / (2 : ℝ) - 1 / q.toReal
  have ha : 0 ≤ a := by
    by_cases hq' : q = ∞
    · simp [a, hq']
    have hq'' : 2 ≤ q.toReal := by simpa using ENNReal.toReal_mono hq' hq
    exact sub_nonneg.mpr (one_div_le_one_div_of_le (by norm_num) hq'')
  have hc := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := C)) hg.eLpNorm_ne_top
  have hf : MemLp f q μ := h.trans_lt (lt_top_iff_ne_top.mpr hc)
  have h₂ : eLpNorm f 2 (μ.restrict s) ≤
      ENNReal.ofReal C * eLpNorm g 2 ν * μ s ^ a := by
    have ht := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hq
      (hf.restrict s).aestronglyMeasurable
    rw [Measure.restrict_apply_univ] at ht
    simpa only [a, ENNReal.toReal_ofNat] using ht.trans
      (mul_le_mul_left ((eLpNorm_mono_measure f Measure.restrict_le_self).trans h) _)
  have htop := ENNReal.mul_ne_top hc (ENNReal.rpow_lt_top_of_nonneg ha
    hs).ne
  have hf₂ : MemLp f 2 (μ.restrict s) := h₂.trans_lt (lt_top_iff_ne_top.mpr htop)
  have hr := ENNReal.toReal_mono htop h₂
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hC,
    ← ENNReal.toReal_rpow] at hr
  rw [hf₂.integral_norm_sq_eq_eLpNorm_toReal_sq, hg.integral_norm_sq_eq_eLpNorm_toReal_sq,
    show 1 - 2 / q.toReal = a * ((2 : ℕ) : ℝ) by dsimp [a]; ring,
    Real.rpow_mul_natCast measureReal_nonneg, ← mul_pow, ← mul_pow]
  exact pow_le_pow_left₀ ENNReal.toReal_nonneg hr _

lemma MemLp.integral_sq_le_of_lintegral_enorm_sq_le {β : Type*}
    {mβ : MeasurableSpace β} {ν : Measure β} {f : α → ℝ} {g : β → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 ν)
    (h : (∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ) ≤ ∫⁻ y, ‖g y‖ₑ ^ 2 ∂ν) :
    (∫ x, f x ^ 2 ∂μ) ≤ ∫ y, g y ^ 2 ∂ν := by
  rw [hf.integral_sq_eq_eLpNorm_toReal_sq, hg.integral_sq_eq_eLpNorm_toReal_sq]
  exact pow_le_pow_left₀ ENNReal.toReal_nonneg (ENNReal.toReal_mono hg.eLpNorm_lt_top.ne
    ((eLpNorm_two_le_iff_lintegral hf.aestronglyMeasurable hg.aestronglyMeasurable).mpr h)) 2

/-- Hölder's inequality in a form stable under zero and infinite integrals.
Only the two majorants must be measurable. -/
theorem lintegral_rpow_le_mul {p : ℝ} (hp : 1 ≤ p) {f g h : α → ℝ≥0∞}
    (hf : AEMeasurable f μ) (hg : AEMeasurable g μ)
    (he : ∀ᵐ x ∂μ, h x ^ p ≤ f x ^ (p - 1) * g x) :
    (∫⁻ x, h x ∂μ) ^ p ≤ (∫⁻ x, f x ∂μ) ^ (p - 1) * ∫⁻ x, g x ∂μ := by
  have hp₀ := zero_lt_one.trans_le hp
  have ha := sub_nonneg.mpr hp
  have hs : (p - 1) * p⁻¹ + p⁻¹ = 1 := by field_simp; ring
  rw [← ENNReal.le_rpow_inv_iff hp₀, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ← ENNReal.rpow_mul]
  refine le_trans (lintegral_mono_ae ?_) (ENNReal.lintegral_mul_norm_pow_le
    hf hg (mul_nonneg ha (by positivity)) (by positivity) hs)
  filter_upwards [he] with x hx
  rw [ENNReal.rpow_mul, ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ENNReal.le_rpow_inv_iff hp₀]
  exact hx

/-- Weighted power mean, including the endpoint exponent and vanishing weights. -/
theorem lintegral_mul_rpow_le {p : ℝ} (hp : 1 ≤ p) {f w : α → ℝ≥0∞}
    (hf : AEMeasurable f μ) (hw : AEMeasurable w μ) :
    (∫⁻ x, f x * w x ∂μ) ^ p ≤
      (∫⁻ x, w x ∂μ) ^ (p - 1) * ∫⁻ x, f x ^ p * w x ∂μ := by
  refine lintegral_rpow_le_mul hp hw ((hf.pow_const p).mul hw) ?_
  refine Filter.Eventually.of_forall fun x => le_of_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (zero_le_one.trans hp), mul_left_comm (w x ^ _)]
  congr 1
  simpa only [sub_add_cancel, ENNReal.rpow_one] using
    ENNReal.rpow_add_of_nonneg (x := w x) (p - 1) 1 (sub_nonneg.mpr hp) zero_le_one

/-- Cauchy–Schwarz in a form that allows infinite lower integrals and an
almost-everywhere pointwise majorant. -/
theorem sq_lintegral_le_mul {f g h : α → ℝ≥0∞} (hf : AEMeasurable f μ) (hg : AEMeasurable g μ)
    (he : ∀ᵐ x ∂μ, h x ^ 2 ≤ f x * g x) :
    (∫⁻ x, h x ∂μ) ^ 2 ≤ (∫⁻ x, f x ∂μ) * ∫⁻ x, g x ∂μ := by
  have ht : (2 : ℝ) - 1 = 1 := by norm_num
  simpa only [ENNReal.rpow_two, ht, ENNReal.rpow_one] using
    lintegral_rpow_le_mul (h := h) (by norm_num : (1 : ℝ) ≤ 2) hf hg
      (by simpa only [ENNReal.rpow_two, ht, ENNReal.rpow_one] using he)

theorem enorm_integral_rpow_le_measure_mul_lintegral [NormedSpace ℝ E] {f : α → E}
    {p : ℝ} (hp : 1 ≤ p) (hf : AEStronglyMeasurable f μ) :
    ‖∫ x, f x ∂μ‖ₑ ^ p ≤ μ Set.univ ^ (p - 1) * ∫⁻ x, ‖f x‖ₑ ^ p ∂μ := by
  refine (ENNReal.rpow_le_rpow (enorm_integral_le_lintegral_enorm f)
    (zero_le_one.trans hp)).trans ?_
  simpa using lintegral_mul_rpow_le hp hf.enorm (aemeasurable_const (b := (1 : ℝ≥0∞)))

theorem enorm_integral_rpow_le_lintegral [IsProbabilityMeasure μ] [NormedSpace ℝ E] {f : α → E}
    {p : ℝ} (hp : 1 ≤ p) (hf : AEStronglyMeasurable f μ) :
    ‖∫ x, f x ∂μ‖ₑ ^ p ≤ ∫⁻ x, ‖f x‖ₑ ^ p ∂μ := by
  simpa using enorm_integral_rpow_le_measure_mul_lintegral hp hf

theorem enorm_integral_sq_le_measure_mul_lintegral [NormedSpace ℝ E] {f : α → E}
    (hf : AEStronglyMeasurable f μ) :
    ‖∫ x, f x ∂μ‖ₑ ^ 2 ≤ μ Set.univ * ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by
  simpa [ENNReal.rpow_two, show (2 : ℝ) - 1 = 1 by norm_num] using
    enorm_integral_rpow_le_measure_mul_lintegral (by norm_num : (1 : ℝ) ≤ 2) hf

/-- The integral over a probability space contracts the mean square. -/
theorem enorm_integral_sq_le_lintegral_enorm_sq [IsProbabilityMeasure μ] [NormedSpace ℝ E]
    {f : α → E} (hf : AEStronglyMeasurable f μ) :
    ‖∫ x, f x ∂μ‖ₑ ^ 2 ≤ ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by
  simpa using enorm_integral_sq_le_measure_mul_lintegral hf

theorem MemLp.norm_integral_sq_le_measure_mul_integral_norm_sq [NormedSpace ℝ E]
    [IsFiniteMeasure μ] {f : α → E} (hf : MemLp f 2 μ) :
    ‖∫ x, f x ∂μ‖ ^ 2 ≤ μ.real Set.univ * ∫ x, ‖f x‖ ^ 2 ∂μ := by
  have h := enorm_integral_sq_le_measure_mul_lintegral hf.aestronglyMeasurable
  rw [← eLpNorm_two_pow_two hf.aestronglyMeasurable,
    hf.eLpNorm_two_pow_two_eq_ofReal_integral_norm_sq] at h
  simpa only [ENNReal.toReal_pow, toReal_enorm, ENNReal.toReal_mul, Measure.real,
      ENNReal.toReal_ofReal (integral_nonneg (fun x => sq_nonneg ‖f x‖) (μ := μ))] using
    ENNReal.toReal_mono (ENNReal.mul_ne_top (measure_ne_top μ _) ENNReal.ofReal_ne_top) h

theorem MemLp.integral_sq_le_measure_mul_integral_sq [IsFiniteMeasure μ] {f : α → ℝ}
    (hf : MemLp f 2 μ) :
    (∫ x, f x ∂μ) ^ 2 ≤ μ.real Set.univ * ∫ x, f x ^ 2 ∂μ := by
  simpa only [Real.norm_eq_abs, sq_abs] using hf.norm_integral_sq_le_measure_mul_integral_norm_sq

/-- A common integrable majorant for small positive translates of a power.
For negative powers the base must be positive almost everywhere. -/
theorem Integrable.exists_bound_add_rpow [IsFiniteMeasure μ] {f : α → ℝ} {q : ℝ}
    (hi : Integrable (fun x => f x ^ q) μ)
    (hf : ∀ᵐ x ∂μ, 0 ≤ f x ∧ (0 < f x ∨ 0 ≤ q)) :
    ∃ D : α → ℝ, Integrable D μ ∧ ∀ᵐ x ∂μ, ∀ ε ∈ Set.Icc (0 : ℝ) 1,
      (ε + f x) ^ q ≤ D x := by
  rcases le_or_gt 0 q with hq | hq
  · refine ⟨fun x => 2 ^ q * (1 + f x ^ q),
      ((integrable_const (1 : ℝ)).add hi).const_mul _, ?_⟩
    filter_upwards [hf] with x hx
    intro ε hε
    have hn := Real.rpow_nonneg hx.1 q
    rcases le_total (f x) 1 with h | h
    · exact (Real.rpow_le_rpow (add_nonneg hε.1 hx.1)
        (show ε + f x ≤ 2 by linarith [hε.2]) hq).trans
        (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right hn))
    · calc
        _ ≤ (2 * f x) ^ q := Real.rpow_le_rpow (add_nonneg hε.1 hx.1)
          (by linarith [hε.2]) hq
        _ ≤ _ := by
          rw [Real.mul_rpow (by norm_num) hx.1]
          exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)
  · refine ⟨_, hi, ?_⟩
    filter_upwards [hf] with x hx
    exact fun ε hε => Real.rpow_le_rpow_of_nonpos (hx.2.resolve_right hq.not_ge)
      (le_add_of_nonneg_left hε.1) hq.le

end MeasureTheory
