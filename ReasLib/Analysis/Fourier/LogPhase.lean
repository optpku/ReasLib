/-
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Fourier.OscillatoryIntegral
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Logarithmic phases away from the stationary point

For the phase `νt - δ log t` all the amplitudes arising in integration
by parts can be expressed in terms of `t ^ (-σ) / (νt - δ)^k`. The same
algebraic inequality controls every positive order `k`, for both signs
of the frequency. No differentiation of the absolute value is needed.
-/

@[expose] public section
noncomputable section
open Real MeasureTheory Set
open scoped FourierTransform

namespace FourierTransform

def logPhase (ν δ t : ℝ) := ν * t - δ * Real.log t

namespace logPhase

variable {ν δ a b t σ : ℝ}

def amplitude (ν δ σ : ℝ) (k : ℕ) (t : ℝ) := t ^ (-σ) / (ν * t - δ) ^ k

/-- Amplitude divided by the derivative of the phase. -/
def weight (ν δ σ : ℝ) (k : ℕ) (t : ℝ) :=
  t ^ (-σ) * t / (ν * t - δ) ^ (k + 1)

theorem pos (h : |δ| < |ν| * a) : 0 < a :=
  pos_of_mul_pos_right ((abs_nonneg _).trans_lt h) (abs_nonneg _)

theorem ne (h : |δ| < |ν| * a) (ht : a ≤ t) : ν * t - δ ≠ 0 := by
  have hlt : |δ| < |ν * t| := by
    rw [abs_mul, abs_of_pos ((pos h).trans_le ht)]
    exact h.trans_le (mul_le_mul_of_nonneg_left ht (abs_nonneg _))
  exact sub_ne_zero.mpr fun he ↦ hlt.ne (congrArg abs he.symm)

theorem hasDerivAt (ν δ : ℝ) (ht : 0 < t) :
    HasDerivAt (logPhase ν δ) ((ν * t - δ) / t) t := by
  convert ((hasDerivAt_id' t).const_mul ν).sub ((Real.hasDerivAt_log ht.ne').const_mul δ) using 1
  · rfl
  field_simp

theorem weight_mul (h : |δ| < |ν| * a) (ht : a ≤ t) (σ : ℝ) (k : ℕ) :
    weight ν δ σ k t * ((ν * t - δ) / t) = amplitude ν δ σ k t := by
  have ht₀ := (pos h).trans_le ht
  unfold weight amplitude
  rw [pow_succ]
  have hne := ne h ht
  generalize ν * t - δ = z at hne ⊢
  field_simp

theorem continuousOn_amplitude (h : |δ| < |ν| * a) (b σ : ℝ) (k : ℕ) :
    ContinuousOn (amplitude ν δ σ k) (Icc a b) :=
  (continuousOn_id.rpow_const (fun _ ht ↦ Or.inl ((pos h).trans_le ht.1).ne')).div
    (by fun_prop) fun _ ht ↦ pow_ne_zero k (ne h ht.1)

theorem continuousOn_weight (h : |δ| < |ν| * a) (b σ : ℝ) (k : ℕ) :
    ContinuousOn (weight ν δ σ k) (Icc a b) :=
  ((continuousOn_id.rpow_const (fun _ ht ↦ Or.inl ((pos h).trans_le ht.1).ne')).mul
    continuousOn_id).div (by fun_prop) fun _ ht ↦ pow_ne_zero (k + 1) (ne h ht.1)

private theorem mul_sq_le {x y : ℝ} (h : |δ| < |ν| * x) (hxy : x ≤ y) :
    y * (ν * x - δ) ^ 2 ≤ x * (ν * y - δ) ^ 2 := by
  have hp : δ ^ 2 ≤ ν ^ 2 * x * y := calc
    _ = |δ| ^ 2 := (sq_abs _).symm
    _ ≤ (|ν| * x) ^ 2 := by gcongr
    _ = ν ^ 2 * x * x := by rw [mul_pow, sq_abs]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hxy (mul_nonneg (sq_nonneg _) (pos h).le)
  nlinarith only [mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr hp)]

/-- Monotonicity for all positive orders of the reciprocal factor. -/
theorem antitoneOn_abs_weight (h : |δ| < |ν| * a) (hσ : 0 ≤ σ) {k : ℕ} (hk : 1 ≤ k) :
    AntitoneOn (fun t ↦ |weight ν δ σ k t|) (Ici a) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have eq (t : ℝ) (ht : a ≤ t) :
      |weight ν δ σ (j + 1) t| =
        t ^ (-σ) * (t / (ν * t - δ) ^ 2) / |ν * t - δ| ^ j := by
    have ht₀ := (pos h).trans_le ht
    rw [weight, abs_div, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht₀ _), abs_of_pos ht₀,
      abs_pow, show j + 1 + 1 = j + 2 from rfl, pow_add, sq_abs]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  intro x hx y hy hxy
  have hx₀ := (pos h).trans_le hx
  have hy₀ := (pos h).trans_le hy
  have hsq := mul_sq_le (h.trans_le (mul_le_mul_of_nonneg_left hx (abs_nonneg _))) hxy
  have hd : |ν * x - δ| ≤ |ν * y - δ| := by
    rw [← sq_le_sq]
    exact le_of_mul_le_mul_left
      ((mul_le_mul_of_nonneg_right hxy (sq_nonneg _)).trans hsq) hx₀
  simp only [Nat.succ_eq_add_one]
  rw [eq x hx, eq y hy]
  exact div_le_div₀ (by positivity) (mul_le_mul (Real.rpow_le_rpow_of_nonpos hx₀ hxy (neg_nonpos.mpr hσ))
    ((div_le_div_iff₀ (sq_pos_of_ne_zero (ne h hy)) (sq_pos_of_ne_zero (ne h hx))).mpr hsq)
    (by positivity) (by positivity))
    (pow_pos (abs_pos.mpr (ne h hx)) _) (pow_le_pow_left₀ (abs_nonneg _) hd _)

theorem hasDerivAt_weight (h : |δ| < |ν| * a) (ht : a ≤ t) (σ : ℝ) (k : ℕ) :
    HasDerivAt (weight ν δ σ k)
      (-((σ + k) * amplitude ν δ σ (k + 1) t + (k + 1) * δ * amplitude ν δ σ (k + 2) t)) t := by
  have ht₀ := (pos h).trans_le ht
  have hne := ne h ht
  have hnum := (Real.hasDerivAt_rpow_const (p := -σ) (.inl ht₀.ne')).mul (hasDerivAt_id' t)
  have hden := (((hasDerivAt_id' t).const_mul ν).sub_const δ).pow (k + 1)
  convert hnum.div hden (pow_ne_zero _ hne) using 1
  · rfl
  simp only [Real.rpow_sub_one ht₀.ne', Nat.cast_add, Nat.cast_one, amplitude,
    Nat.add_sub_cancel, Pi.pow_apply, Pi.mul_apply, mul_one]
  generalize hz : ν * t - δ = z at hne ⊢
  rw [show k + 2 = k + 1 + 1 from rfl, pow_succ z (k + 1), pow_succ z k]
  field_simp
  linear_combination ((k : ℝ) + 1) * hz

/-- Truncated Fourier integral with a logarithmic phase. -/
def integral (ν δ σ : ℝ) (k : ℕ) (a b : ℝ) : ℂ :=
  ∫ t in Icc a b, amplitude ν δ σ k t * (𝐞 (logPhase ν δ t) : ℂ)

def boundary (ν δ σ : ℝ) (k : ℕ) (t : ℝ) : ℂ :=
  weight ν δ σ k t * (𝐞 (logPhase ν δ t) : ℂ) / (2 * π * Complex.I)

private theorem continuousOn (ν δ : ℝ) (ha : 0 < a) (b : ℝ) :
    ContinuousOn (logPhase ν δ) (Icc a b) :=
  (continuousOn_const.mul continuousOn_id).sub
    (continuousOn_const.mul (Real.continuousOn_log.mono fun _ hx ↦ (ha.trans_le hx.1).ne'))

private theorem slope (ν δ : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun t ↦ (ν * t - δ) / t) volume a b :=
  ContinuousOn.intervalIntegrable_of_Icc hab <|
    ((continuousOn_const.mul continuousOn_id).sub continuousOn_const).div
      continuousOn_id fun _ ht ↦ (ha.trans_le ht.1).ne'

private theorem integral_eq (h : |δ| < |ν| * a) (σ : ℝ) (k : ℕ) (b : ℝ) :
    integral ν δ σ k a b =
      ∫ t in Icc a b, (↑(weight ν δ σ k t * ((ν * t - δ) / t)) : ℂ) * 𝐞 (logPhase ν δ t) := by
  exact setIntegral_congr_fun measurableSet_Icc fun t ht ↦ by rw [weight_mul h ht.1]

theorem norm_integral_le (hab : a ≤ b) (h : |δ| < |ν| * a)
    (hσ : 0 ≤ σ) {k : ℕ} (hk : 1 ≤ k) :
    ‖integral ν δ σ k a b‖ ≤ |weight ν δ σ k a| / π := by
  rw [integral_eq h]
  exact norm_integral_mul_fourierChar_le hab (continuousOn ν δ (pos h) b)
    (fun _ ht ↦ hasDerivAt ν δ ((pos h).trans ht.1)) (slope ν δ (pos h) hab)
    (continuousOn_weight h _ _ _) ((antitoneOn_abs_weight h hσ hk).mono Icc_subset_Ici_self)

private theorem integrable (h : |δ| < |ν| * a) (σ b : ℝ) (k : ℕ) :
    IntegrableOn (fun t ↦ amplitude ν δ σ k t * (𝐞 (logPhase ν δ t) : ℂ)) (Icc a b) :=
  ((Complex.continuous_ofReal.comp_continuousOn (continuousOn_amplitude h _ _ _)).mul
    (continuous_subtype_val.comp_continuousOn
      (continuous_fourierChar.comp_continuousOn (continuousOn ν δ (pos h) b)))).integrableOn_Icc

/-- Integration by parts at arbitrary order. Subsequent terms have the
same phase and strictly larger exponents on the linear denominator. -/
theorem integral_recurrence (hab : a ≤ b) (h : |δ| < |ν| * a) (σ : ℝ) (k : ℕ) :
    integral ν δ σ k a b = boundary ν δ σ k b - boundary ν δ σ k a +
      ((σ + k) * integral ν δ σ (k + 1) a b +
        (k + 1) * δ * integral ν δ σ (k + 2) a b) / (2 * π * Complex.I) := by
  let dg : ℝ → ℝ := fun t ↦ -((σ + k) * amplitude ν δ σ (k + 1) t +
    (k + 1) * δ * amplitude ν δ σ (k + 2) t)
  have hdc : ContinuousOn dg (Icc a b) :=
    ((continuousOn_const.mul (continuousOn_amplitude h _ _ _)).add
      (continuousOn_const.mul (continuousOn_amplitude h _ _ _))).neg
  rw [integral_eq h, integral_mul_fourierChar_eq_sub hab (continuousOn ν δ (pos h) b)
    (fun t ht ↦ hasDerivAt ν δ ((pos h).trans ht.1)) (slope ν δ (pos h) hab)
    (continuousOn_weight h _ _ _) (fun t ht ↦ hasDerivAt_weight h ht.1.le σ k)
    (hdc.intervalIntegrable_of_Icc hab)]
  simp only [boundary, integral, Complex.ofReal_neg, Complex.ofReal_add, Complex.ofReal_mul,
    Complex.ofReal_natCast, Complex.ofReal_one, neg_mul, add_mul (_ * _) (_ * _),
    integral_neg, neg_div, sub_neg_eq_add]
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add
    ((integrable h σ b (k + 1)).const_mul _) ((integrable h σ b (k + 2)).const_mul _)]
  simp only [mul_assoc]

/-- Explicit size of the boundary weight at the left endpoint. -/
theorem abs_weight (h : |δ| < |ν| * a) (σ : ℝ) (k : ℕ) :
    |weight ν δ σ k a| = a ^ (-(σ + k)) / |ν - δ / a| ^ (k + 1) := by
  have ha := pos h
  rw [weight, abs_div, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ha _),
    abs_of_pos ha, abs_pow, show ν * a - δ = (ν - δ / a) * a by field_simp, abs_mul,
    abs_of_pos ha, mul_pow, pow_succ a k, neg_add, Real.rpow_add ha, Real.rpow_neg ha.le (k : ℝ),
    Real.rpow_natCast, div_mul_eq_div_div]
  simp only [div_eq_mul_inv, mul_inv]
  field_simp

/-- The leading boundary term leaves an error of order two in the
distance from the stationary frequency. -/
theorem norm_integral_sub_le (hab : a ≤ b) (h : |δ| < |ν| * a) (hσ : 0 ≤ σ) :
    ‖integral ν δ σ 0 a b - (boundary ν δ σ 0 b - boundary ν δ σ 0 a)‖ ≤
      a ^ (-(σ + 1)) / (2 * π ^ 2) *
        (σ / (ν - δ / a) ^ 2 + |δ / a| / |ν - δ / a| ^ 3) := by
  have ha := pos h
  rw [integral_recurrence hab h, add_sub_cancel_left, norm_div]
  simp only [Nat.cast_zero, add_zero, zero_add, one_mul, norm_mul, Complex.norm_I,
    Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos pi_pos, mul_one]
  refine (div_le_div_of_nonneg_right (norm_add_le _ _) (by positivity)).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonneg hσ]
  refine (div_le_div_of_nonneg_right (add_le_add
    (mul_le_mul_of_nonneg_left (norm_integral_le hab h hσ le_rfl) hσ)
    (mul_le_mul_of_nonneg_left (norm_integral_le hab h hσ (by decide)) (abs_nonneg δ)))
    (by positivity)).trans_eq ?_
  rw [abs_weight h, abs_weight h, Nat.cast_one, Nat.cast_ofNat,
    show -(σ + 2) = -(σ + 1) - 1 by ring, Real.rpow_sub_one ha.ne',
    abs_div δ, abs_of_pos ha, sq_abs]
  ring

end logPhase
end FourierTransform
