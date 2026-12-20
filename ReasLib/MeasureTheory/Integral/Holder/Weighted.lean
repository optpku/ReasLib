/-
Integration reference: https://github.com/qinz1yang/differential-geometry
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.MeanInequalities

/-!
# Finite Hölder products and interpolation

The weights are reciprocal exponents. Nonnegative weights allow zero
and one, including the endpoints of the interpolation inequalities.
-/

public section

open Filter
open scoped ENNReal BigOperators MeasureTheory

namespace MeasureTheory.Holder

variable {α ι : Type*} [MeasurableSpace α] {μ : Measure α}

theorem holder_integral_prod_rpow_le_prod_integral_rpow
    (t : Finset ι) (f : ι → α → ℝ) (θ : ι → ℝ)
    (hf_int : ∀ i ∈ t, Integrable (f i) μ)
    (hf_nn : ∀ i ∈ t, 0 ≤ᵐ[μ] f i)
    (hθ : ∀ i ∈ t, 0 ≤ θ i) (hθ1 : ∑ i ∈ t, θ i = 1) :
    ∫ x, ∏ i ∈ t, f i x ^ θ i ∂μ ≤ ∏ i ∈ t, (∫ x, f i x ∂μ) ^ θ i := by
  classical
  have hae : ∀ᵐ x ∂μ, ∀ i ∈ t, 0 ≤ f i x :=
    (Filter.eventually_all_finset t).mpr fun i hi => hf_nn i hi
  have hmeas : ∀ i ∈ t, AEMeasurable (f i) μ := fun i hi => (hf_int i hi).aemeasurable
  have hF_meas : AEMeasurable (fun x => ∏ i ∈ t, f i x ^ θ i) μ :=
    Finset.aemeasurable_fun_prod t fun i hi => (hmeas i hi).pow_const (θ i)
  have hF_nn : 0 ≤ᵐ[μ] fun x => ∏ i ∈ t, f i x ^ θ i := by
    filter_upwards [hae] with x hx
    exact Finset.prod_nonneg fun i hi => Real.rpow_nonneg (hx i hi) (θ i)
  rw [integral_eq_lintegral_of_nonneg_ae hF_nn hF_meas.aestronglyMeasurable]
  have hoR : ∀ i ∈ t, AEMeasurable (fun x => ENNReal.ofReal (f i x)) μ :=
    fun i hi => ENNReal.measurable_ofReal.comp_aemeasurable (hmeas i hi)
  have hlin := ENNReal.lintegral_prod_norm_pow_le t hoR hθ1 hθ
  have hcongr : (∫⁻ x, ENNReal.ofReal (∏ i ∈ t, f i x ^ θ i) ∂μ) =
      ∫⁻ x, ∏ i ∈ t, ENNReal.ofReal (f i x) ^ θ i ∂μ := by
    refine lintegral_congr_ae ?_
    filter_upwards [hae] with x hx
    rw [ENNReal.ofReal_prod_of_nonneg fun i hi => Real.rpow_nonneg (hx i hi) (θ i)]
    exact Finset.prod_congr rfl fun i hi =>
      (ENNReal.ofReal_rpow_of_nonneg (hx i hi) (hθ i hi)).symm
  have hfin : ∀ i ∈ t, (∫⁻ x, ENNReal.ofReal (f i x) ∂μ) ≠ ⊤ :=
    fun i hi => (Integrable.lintegral_lt_top (hf_int i hi)).ne
  have hRfin : (∏ i ∈ t, (∫⁻ x, ENNReal.ofReal (f i x) ∂μ) ^ θ i) ≠ ⊤ :=
    (ENNReal.prod_lt_top fun i hi =>
      ENNReal.rpow_lt_top_of_nonneg (hθ i hi) (hfin i hi)).ne
  calc
    (∫⁻ x, ENNReal.ofReal (∏ i ∈ t, f i x ^ θ i) ∂μ).toReal ≤
        (∏ i ∈ t, (∫⁻ x, ENNReal.ofReal (f i x) ∂μ) ^ θ i).toReal := by
      refine ENNReal.toReal_mono hRfin ?_
      rw [hcongr]
      exact hlin
    _ = ∏ i ∈ t, (∫ x, f i x ∂μ) ^ θ i := by
      rw [ENNReal.toReal_prod]
      refine Finset.prod_congr rfl fun i hi => ?_
      rw [← ENNReal.toReal_rpow,
        integral_eq_lintegral_of_nonneg_ae (hf_nn i hi)
          (hf_int i hi).aestronglyMeasurable]

theorem holder_integral_mul_rpow_le
    {f g : α → ℝ} {theta : ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ)
    (hf_nn : 0 ≤ᵐ[μ] f) (hg_nn : 0 ≤ᵐ[μ] g)
    (htheta : 0 ≤ theta) (htheta_one : theta ≤ 1) :
    ∫ x, f x ^ theta * g x ^ (1 - theta) ∂μ ≤
      (∫ x, f x ∂μ) ^ theta * (∫ x, g x ∂μ) ^ (1 - theta) := by
  let F : Fin 2 → α → ℝ := ![f, g]
  let Theta : Fin 2 → ℝ := ![theta, 1 - theta]
  have h := holder_integral_prod_rpow_le_prod_integral_rpow
    (Finset.univ : Finset (Fin 2)) F Theta
    (by
      intro i _
      fin_cases i
      · simpa [F] using hf
      · simpa [F] using hg)
    (by
      intro i _
      fin_cases i
      · simpa [F] using hf_nn
      · simpa [F] using hg_nn)
    (by
      intro i _
      fin_cases i
      · simpa [Theta] using htheta
      · simpa [Theta] using sub_nonneg.mpr htheta_one)
    (by simp [Theta, Fin.sum_univ_two])
  simpa [F, Theta, Fin.prod_univ_two] using h

theorem integral_rpow_le_interpolation
    {f : α → ℝ} {p q theta : ℝ}
    (hp : 0 < p) (hq : 0 < q)
    (hfp : Integrable (fun x => f x ^ p) μ)
    (hfq : Integrable (fun x => f x ^ q) μ)
    (hf_nonneg : 0 ≤ᵐ[μ] f)
    (htheta : 0 ≤ theta) (htheta_one : theta ≤ 1) :
    (∫ x, f x ^ (theta * p + (1 - theta) * q) ∂μ) ≤
      (∫ x, f x ^ p ∂μ) ^ theta *
        (∫ x, f x ^ q ∂μ) ^ (1 - theta) := by
  have h := holder_integral_mul_rpow_le hfp hfq
    (hf_nonneg.mono fun x hx => Real.rpow_nonneg hx p)
    (hf_nonneg.mono fun x hx => Real.rpow_nonneg hx q)
    htheta htheta_one
  have hpoint : ∀ᵐ x ∂μ,
      (f x ^ p) ^ theta * (f x ^ q) ^ (1 - theta) =
        f x ^ (theta * p + (1 - theta) * q) := by
    filter_upwards [hf_nonneg] with x hx
    by_cases hzero : f x = 0
    · have hexponent : 0 < theta * p + (1 - theta) * q := by
        nlinarith [mul_nonneg htheta hp.le,
          mul_nonneg (sub_nonneg.mpr htheta_one) hq.le]
      by_cases htheta_zero : theta = 0
      · simp [hzero, htheta_zero, Real.zero_rpow hp.ne', Real.zero_rpow hq.ne']
      by_cases htheta_one_eq : theta = 1
      · simp [hzero, htheta_one_eq, Real.zero_rpow hp.ne', Real.zero_rpow hq.ne']
      have htheta_pos : 0 < theta := lt_of_le_of_ne htheta (Ne.symm htheta_zero)
      have hone_sub_pos : 0 < 1 - theta := sub_pos.mpr
        (lt_of_le_of_ne htheta_one htheta_one_eq)
      simp [hzero, Real.zero_rpow hp.ne', Real.zero_rpow hq.ne',
        Real.zero_rpow hexponent.ne', Real.zero_rpow htheta_pos.ne',
        Real.zero_rpow hone_sub_pos.ne']
    · have hpos : 0 < f x := lt_of_le_of_ne hx (Ne.symm hzero)
      rw [← Real.rpow_mul hpos.le, ← Real.rpow_mul hpos.le,
        ← Real.rpow_add hpos]
      congr 1
      ring
  rw [integral_congr_ae hpoint] at h
  exact h

theorem integral_rpow_root_le_interpolation
    {f : α → ℝ} {p q r theta : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (htheta : 0 ≤ theta) (htheta_one : theta ≤ 1)
    (hq_eq : q = theta * p + (1 - theta) * r)
    (hfp : Integrable (fun x => f x ^ p) μ)
    (hfr : Integrable (fun x => f x ^ r) μ)
    (hf_nonneg : 0 ≤ᵐ[μ] f) :
    (∫ x, f x ^ q ∂μ) ^ (1 / q) ≤
      ((∫ x, f x ^ p ∂μ) ^ (1 / p)) ^ (theta * p / q) *
        ((∫ x, f x ^ r ∂μ) ^ (1 / r)) ^ ((1 - theta) * r / q) := by
  have hmoment := integral_rpow_le_interpolation hp hr hfp hfr hf_nonneg
    htheta htheta_one
  rw [← hq_eq] at hmoment
  have hpint : 0 ≤ ∫ x, f x ^ p ∂μ :=
    integral_nonneg_of_ae (hf_nonneg.mono fun x hx => Real.rpow_nonneg hx p)
  have hqint : 0 ≤ ∫ x, f x ^ q ∂μ :=
    integral_nonneg_of_ae (hf_nonneg.mono fun x hx => Real.rpow_nonneg hx q)
  have hrint : 0 ≤ ∫ x, f x ^ r ∂μ :=
    integral_nonneg_of_ae (hf_nonneg.mono fun x hx => Real.rpow_nonneg hx r)
  have hroot := Real.rpow_le_rpow hqint hmoment (div_nonneg zero_le_one hq.le)
  calc
    (∫ x, f x ^ q ∂μ) ^ (1 / q) ≤
        ((∫ x, f x ^ p ∂μ) ^ theta *
          (∫ x, f x ^ r ∂μ) ^ (1 - theta)) ^ (1 / q) := hroot
    _ = ((∫ x, f x ^ p ∂μ) ^ (1 / p)) ^ (theta * p / q) *
        ((∫ x, f x ^ r ∂μ) ^ (1 / r)) ^ ((1 - theta) * r / q) := by
      rw [Real.mul_rpow (Real.rpow_nonneg hpint theta)
        (Real.rpow_nonneg hrint (1 - theta))]
      rw [← Real.rpow_mul hpint, ← Real.rpow_mul hrint]
      rw [← Real.rpow_mul hpint, ← Real.rpow_mul hrint]
      congr 1
      · field_simp [hp.ne', hq.ne']
      · field_simp [hq.ne', hr.ne']

theorem integrable_rpow_of_integrable_rpow
    [IsFiniteMeasure μ] {f : α → ℝ} {p q : ℝ}
    (hp : 0 ≤ p) (hpq : p ≤ q)
    (hf : AEMeasurable f μ) (hf_nonneg : 0 ≤ᵐ[μ] f)
    (hfq : Integrable (fun x => f x ^ q) μ) :
    Integrable (fun x => f x ^ p) μ := by
  apply (hfq.add (integrable_const (1 : ℝ))).mono'
    (hf.pow_const p).aestronglyMeasurable
  filter_upwards [hf_nonneg] with x hx
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hx p)]
  by_cases hfx : f x ≤ 1
  · exact (Real.rpow_le_one hx hfx hp).trans (le_add_of_nonneg_left (Real.rpow_nonneg hx q))
  · exact (Real.rpow_le_rpow_of_exponent_le (le_of_not_ge hfx) hpq).trans
      (le_add_of_nonneg_right zero_le_one)

theorem integral_rpow_le_integral_rpow_mul_measure
    [IsFiniteMeasure μ] {f : α → ℝ} {p q : ℝ}
    (hp : 0 ≤ p) (hq : 0 < q) (hpq : p ≤ q)
    (hf_nonneg : 0 ≤ᵐ[μ] f)
    (hfq : Integrable (fun x => f x ^ q) μ) :
    (∫ x, f x ^ p ∂μ) ≤
      (∫ x, f x ^ q ∂μ) ^ (p / q) *
        μ.real Set.univ ^ (1 - p / q) := by
  have htheta : 0 ≤ p / q := div_nonneg hp hq.le
  have htheta_one : p / q ≤ 1 := (div_le_one hq).2 hpq
  have hone : Integrable (fun _ : α => (1 : ℝ)) μ := integrable_const _
  have h := holder_integral_mul_rpow_le
    (f := fun x => f x ^ q) (g := fun _ : α => (1 : ℝ))
    hfq hone
    (hf_nonneg.mono fun x hx => Real.rpow_nonneg hx q)
    (Filter.Eventually.of_forall fun _ => zero_le_one)
    htheta htheta_one
  have hpoint : ∀ᵐ x ∂μ,
      (f x ^ q) ^ (p / q) * (1 : ℝ) ^ (1 - p / q) = f x ^ p := by
    filter_upwards [hf_nonneg] with x hx
    rw [Real.one_rpow, mul_one, ← Real.rpow_mul hx]
    congr 2
    field_simp [hq.ne']
  rw [integral_congr_ae hpoint] at h
  simpa only [integral_const, smul_eq_mul, mul_one] using h

theorem integral_rpow_root_mono_of_measure_le_one
    [IsFiniteMeasure μ] {f : α → ℝ} {p q : ℝ}
    (hp : 0 < p) (hpq : p ≤ q)
    (hf_nonneg : 0 ≤ᵐ[μ] f)
    (hfq : Integrable (fun x => f x ^ q) μ)
    (hmass : μ.real Set.univ ≤ 1) :
    (∫ x, f x ^ p ∂μ) ^ (1 / p) ≤
      (∫ x, f x ^ q ∂μ) ^ (1 / q) := by
  have hq : 0 < q := hp.trans_le hpq
  have hratio_le : p / q ≤ 1 := (div_le_one hq).2 hpq
  have hmass_power : μ.real Set.univ ^ (1 - p / q) ≤ 1 := by
    exact Real.rpow_le_one ENNReal.toReal_nonneg hmass
      (sub_nonneg.mpr hratio_le)
  have hq_integral : 0 ≤ ∫ x, f x ^ q ∂μ :=
    integral_nonneg_of_ae (hf_nonneg.mono fun x hx => Real.rpow_nonneg hx q)
  have hp_integral : 0 ≤ ∫ x, f x ^ p ∂μ :=
    integral_nonneg_of_ae (hf_nonneg.mono fun x hx => Real.rpow_nonneg hx p)
  have hholder := integral_rpow_le_integral_rpow_mul_measure
    hp.le hq hpq hf_nonneg hfq
  have hmoment : (∫ x, f x ^ p ∂μ) ≤
      (∫ x, f x ^ q ∂μ) ^ (p / q) := by
    calc
      (∫ x, f x ^ p ∂μ) ≤
          (∫ x, f x ^ q ∂μ) ^ (p / q) *
            μ.real Set.univ ^ (1 - p / q) := hholder
      _ ≤ (∫ x, f x ^ q ∂μ) ^ (p / q) * 1 :=
        mul_le_mul_of_nonneg_left hmass_power
          (Real.rpow_nonneg hq_integral (p / q))
      _ = (∫ x, f x ^ q ∂μ) ^ (p / q) := mul_one _
  have hroot := Real.rpow_le_rpow hp_integral hmoment
    (div_nonneg zero_le_one hp.le)
  calc
    (∫ x, f x ^ p ∂μ) ^ (1 / p) ≤
        ((∫ x, f x ^ q ∂μ) ^ (p / q)) ^ (1 / p) := hroot
    _ = (∫ x, f x ^ q ∂μ) ^ (1 / q) := by
      rw [← Real.rpow_mul hq_integral]
      congr 1
      field_simp [hp.ne', hq.ne']

/-- The product of interpolated bounds retains exactly one factor of the high
norm when the weights sum to one. Valid also when either norm is zero. -/
theorem prod_interpolation (t : Finset ι) {θ : ι → ℝ}
    (hθ : ∀ i ∈ t, 0 ≤ θ i) (hs : ∑ i ∈ t, θ i = 1)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (C : ℝ) :
    (∏ i ∈ t, C * A ^ (2 * (1 - θ i)) * B ^ (2 * θ i)) =
      C ^ t.card * A ^ (2 * (t.card - 1)) * B ^ 2 := by
  have hc : 1 ≤ t.card := Finset.card_pos.mpr <| by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty] at hs
    exact zero_ne_one hs
  have hθ' (i) (hi : i ∈ t) : θ i ≤ 1 :=
    (Finset.single_le_sum hθ hi).trans_eq hs
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,
    ← Real.rpow_sum_of_nonneg hA (fun i hi => mul_nonneg zero_le_two (sub_nonneg.mpr (hθ' i hi))),
    ← Real.rpow_sum_of_nonneg hB (fun i hi => mul_nonneg zero_le_two (hθ i hi)),
    ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib, hs, Finset.sum_const,
    nsmul_eq_mul, mul_one, mul_one]
  rw [← Real.rpow_natCast A (2 * (t.card - 1)), ← Real.rpow_natCast B 2]
  simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hc, Nat.cast_one]

/-- Scaled Young inequality for complementary weights. A single integer `k`
can absorb every ratio `a / b ≤ k`, including the endpoint `a = 0`. -/
theorem scaled_young {a b X Y t : ℝ} {k : ℕ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs : a + b = 1) (hk : a ≤ k * b) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (ht : 0 < t) (ht1 : t ≤ 1) :
    X ^ a * Y ^ b ≤ t * X + (1 / t) ^ k * Y := by
  have h : 1 ≤ t ^ a * ((1 / t) ^ k) ^ b := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), one_div, Real.inv_rpow ht.le,
      ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos ht _)]
    exact Real.rpow_le_rpow_of_exponent_ge ht ht1 hk
  have h₁ := mul_nonneg ht.le hX
  have h₂ := mul_nonneg (pow_nonneg (one_div_nonneg.mpr ht.le) k) hY
  calc
    _ ≤ (t ^ a * ((1 / t) ^ k) ^ b) * (X ^ a * Y ^ b) :=
      le_mul_of_one_le_left (mul_nonneg (Real.rpow_nonneg hX _) (Real.rpow_nonneg hY _)) h
    _ = (t * X) ^ a * ((1 / t) ^ k * Y) ^ b := by
      rw [Real.mul_rpow ht.le hX, Real.mul_rpow (by positivity) hY, mul_mul_mul_comm]
    _ ≤ a * (t * X) + b * ((1 / t) ^ k * Y) :=
      Real.geom_mean_le_arith_mean2_weighted ha hb h₁ h₂ hs
    _ ≤ _ := add_le_add (mul_le_of_le_one_left h₁ (by linarith))
      (mul_le_of_le_one_left h₂ (by linarith))

section Compact

variable [TopologicalSpace α] [OpensMeasurableSpace α] [CompactSpace α]
  [IsFiniteMeasureOnCompacts μ]

/-- Two continuous nonnegative functions on a compact space satisfy Hölder
without any additional integrability hypotheses. -/
theorem integral_mul_le {f g : α → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hf₀ : ∀ x, 0 ≤ f x) (hg₀ : ∀ x, 0 ≤ g x) {p q : ℝ} (hpq : p.HolderConjugate q) :
    ∫ x, f x * g x ∂μ ≤ (∫ x, f x ^ p ∂μ) ^ (1 / p) * (∫ x, g x ^ q ∂μ) ^ (1 / q) :=
  integral_mul_le_Lp_mul_Lq_of_nonneg hpq (Eventually.of_forall hf₀) (Eventually.of_forall hg₀)
    (hf.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hg.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))

/-- Finite Hölder for continuous factors, parameterized by positive reciprocal
exponents. The case of a single factor with exponent one is included. -/
theorem integral_prod_le (t : Finset ι) (f : ι → α → ℝ) (θ : ι → ℝ)
    (hf : ∀ i ∈ t, Continuous (f i)) (hf₀ : ∀ i ∈ t, ∀ x, 0 ≤ f i x)
    (hθ : ∀ i ∈ t, 0 < θ i) (hθ1 : ∑ i ∈ t, θ i = 1) :
    ∫ x, ∏ i ∈ t, f i x ∂μ ≤ ∏ i ∈ t, (∫ x, f i x ^ (1 / θ i) ∂μ) ^ θ i := by
  let F (i : ι) (x : α) := f i x ^ (1 / θ i)
  have hint (i) (hi : i ∈ t) : Integrable (F i) μ :=
    ((hf i hi).rpow_const fun _ => Or.inr (one_div_nonneg.mpr (hθ i hi).le)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  refine le_trans (le_of_eq (integral_congr_ae ?_))
    (holder_integral_prod_rpow_le_prod_integral_rpow t F θ hint
      (fun i hi => Eventually.of_forall fun x => Real.rpow_nonneg (hf₀ i hi x) _)
      (fun i hi => (hθ i hi).le) hθ1)
  exact Eventually.of_forall fun x => Finset.prod_congr rfl fun i hi => by
    dsimp only [F]
    rw [← Real.rpow_mul (hf₀ i hi x), one_div, inv_mul_cancel₀ (hθ i hi).ne', Real.rpow_one]

end Compact

end MeasureTheory.Holder
