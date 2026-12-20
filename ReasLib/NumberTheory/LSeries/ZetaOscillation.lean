/-
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Fourier.FinitePoisson
public import ReasLib.Analysis.Fourier.LogPhase
public import ReasLib.Analysis.SpecialFunctions.Pow.OfReal

/-!
# Fourier coefficients of a truncated complex power

The logarithmic phase incorporates the imaginary part of the exponent.
At half-integer endpoints the two boundary terms for opposite frequencies
combine into a single rational function of the squared frequency.
-/

@[expose] public section
noncomputable section
open Real Complex MeasureTheory Set
open scoped FourierTransform

theorem Complex.ofReal_cpow_split_re_im {t : ℝ} (ht : 0 < t) (s : ℂ) :
    (t : ℂ) ^ s = (t ^ s.re : ℝ) * cexp (s.im * I * Real.log t) := by
  have ht₀ := Complex.ofReal_ne_zero.mpr ht.ne'
  conv_lhs => rw [← re_add_im s]
  rw [cpow_add _ _ ht₀, ofReal_cpow ht.le, cpow_def_of_ne_zero ht₀ (s.im * I),
    ofReal_log ht.le, mul_comm (Complex.log ↑t)]

namespace FourierTransform

theorem cpow_mul_fourierChar {t : ℝ} (ht : 0 < t) (s : ℂ) (ν : ℝ) :
    (t : ℂ) ^ (-s) * 𝐞 (ν * t) =
      (t ^ (-s.re) : ℝ) * (𝐞 (logPhase ν (s.im / (2 * π)) t) : ℂ) := by
  rw [ofReal_cpow_split_re_im ht, neg_re, neg_im, fourierChar_apply, fourierChar_apply,
    mul_assoc, ← Complex.exp_add]
  unfold logPhase
  push_cast
  congr 2
  field_simp
  ring

theorem fourier_indicator_cpow_neg {a : ℝ} (ha : 0 < a) (b : ℝ) (s : ℂ) (ν : ℝ) :
    𝓕 ((Icc a b).indicator (fun t : ℝ ↦ (t : ℂ) ^ (-s))) ν =
      logPhase.integral (-ν) (s.im / (2 * π)) s.re 0 a b := by
  rw [fourier_indicator_eq_integral_fourierChar measurableSet_Icc]
  refine setIntegral_congr_fun measurableSet_Icc fun t ht ↦ ?_
  rw [smul_eq_mul, mul_comm, cpow_mul_fourierChar (ha.trans_le ht.1)]
  simp [logPhase.amplitude]

/-- Signed contribution of the left endpoint at frequency `n+1`. -/
def cpowBoundary (s : ℂ) (n : ℕ) (t : ℝ) : ℂ :=
  let θ := s.im / (2 * π * t)
  (t : ℂ) ^ (-s) / (2 * π * I) * ((-1 : ℂ) ^ (n + 2) * 2 * θ / ((n + 1) ^ 2 - θ ^ 2))

private theorem boundary_eq {t : ℝ} (ht : 0 < t) (s : ℂ) (ν : ℝ) :
    logPhase.boundary ν (s.im / (2 * π)) s.re 0 t =
      (t : ℂ) ^ (-s) * 𝐞 (ν * t) / (2 * π * I) / (↑(ν - s.im / (2 * π * t)) : ℂ) := by
  rw [cpow_mul_fourierChar ht, logPhase.boundary, logPhase.weight,
    show ν * t - s.im / (2 * π) = (ν - s.im / (2 * π * t)) * t by field_simp]
  rw [zero_add, pow_one, mul_div_mul_right _ _ ht.ne', ofReal_div]
  ring

private theorem boundary_pair {a t : ℝ} (hat : a ≤ t) (ht : Int.fract t = 1 / 2)
    (s : ℂ) (ha : |s.im| / (2 * π) < a) (n : ℕ) :
    let δ := s.im / (2 * π)
    logPhase.boundary (-(n + 1)) δ s.re 0 t + logPhase.boundary (n + 1) δ s.re 0 t =
      -cpowBoundary s n t := by
  have ht₀ : 0 < t := (lt_of_le_of_lt (by positivity) ha).trans_le hat
  let θ := s.im / (2 * π * t)
  have hθ : |θ| < (n : ℝ) + 1 := by
    rw [show θ = s.im / (2 * π) / t by rw [div_div],
      abs_div, abs_div, abs_of_pos two_pi_pos, abs_of_pos ht₀, div_lt_iff₀ ht₀]
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have h₁ : (n : ℂ) + 1 - θ ≠ 0 := by
    exact_mod_cast (Complex.ofReal_ne_zero.mpr (sub_pos.mpr (abs_lt.mp hθ).2).ne')
  have h₂ : -((n : ℂ) + 1) - θ ≠ 0 := by
    exact_mod_cast (Complex.ofReal_ne_zero.mpr (sub_neg.mpr (abs_lt.mp hθ).1).ne)
  have hp := fourierChar_int_mul_of_fract_eq_half ht ((n : ℤ) + 1)
  have hm := fourierChar_int_mul_of_fract_eq_half ht (-((n : ℤ) + 1))
  simp only [Int.cast_add, Int.cast_natCast, Int.cast_one, Int.cast_neg, zpow_neg,
    zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_natCast, zpow_one, mul_neg_one,
    inv_neg, ← inv_pow, inv_one] at hp hm
  dsimp only [cpowBoundary]
  rw [boundary_eq ht₀, boundary_eq ht₀, hp, hm]
  simp only [ofReal_sub, ofReal_neg, ofReal_add, ofReal_natCast, ofReal_one]
  change _ / ((-((n : ℂ) + 1)) - θ) + _ / ((n : ℂ) + 1 - θ) = _
  rw [sq_sub_sq, show (n : ℂ) + 1 + θ = -(-((n : ℂ) + 1) - θ) by ring, pow_add]
  generalize (θ : ℂ) = w at h₁ h₂ ⊢
  field_simp
  ring

/-- Paired Fourier coefficients beyond the stationary phase threshold.
The same explicit quadratic and cubic majorants work on the imaginary
axis and for positive real parts. -/
theorem norm_fourier_indicator_cpow_pair_sub_le {a b : ℝ} (hab : a ≤ b)
    (ha' : Int.fract a = 1 / 2) (hb' : Int.fract b = 1 / 2) {s : ℂ}
    (hσ : 0 ≤ s.re) (ha : |s.im| / (2 * π) < a) (n : ℕ) :
    let θ := s.im / (2 * π * a)
    let f := (Icc a b).indicator fun t : ℝ ↦ (t : ℂ) ^ (-s)
    ‖𝓕 f (n + 1) + 𝓕 f (-(n + 1)) - (cpowBoundary s n a - cpowBoundary s n b)‖ ≤
      a ^ (-(s.re + 1)) / (2 * π ^ 2) *
        (s.re * (1 / (n + 1 - θ)^2 + 1 / (n + 1 + θ)^2) +
          |θ| * (1 / (n + 1 - θ)^3 + 1 / (n + 1 + θ)^3)) := by
  let δ := s.im / (2 * π)
  have ha₀ : 0 < a := lt_of_le_of_lt (by positivity) ha
  have hlt : |δ| < a := by rwa [abs_div, abs_of_pos two_pi_pos]
  have hν : |δ| < |(n : ℝ) + 1| * a := by
    rw [abs_of_pos (by positivity : 0 < (n : ℝ) + 1)]
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hneg : |δ| < |-((n : ℝ) + 1)| * a := by rwa [abs_neg]
  have hθ : |δ / a| < 1 := by rwa [abs_div, abs_of_pos ha₀, div_lt_one ha₀]
  have hp : 0 < (n : ℝ) + 1 - δ / a := by linarith [(abs_lt.mp hθ).2, Nat.cast_nonneg (α := ℝ) n]
  have hm : 0 < (n : ℝ) + 1 + δ / a := by linarith [(abs_lt.mp hθ).1, Nat.cast_nonneg (α := ℝ) n]
  let R (ν : ℝ) := logPhase.integral ν δ s.re 0 a b -
    (logPhase.boundary ν δ s.re 0 b - logPhase.boundary ν δ s.re 0 a)
  dsimp only
  rw [fourier_indicator_cpow_neg ha₀, fourier_indicator_cpow_neg ha₀, neg_neg,
    show s.im / (2 * π * a) = δ / a by rw [div_div]]
  have heq : logPhase.integral (-(n + 1)) δ s.re 0 a b +
      logPhase.integral (n + 1) δ s.re 0 a b - (cpowBoundary s n a - cpowBoundary s n b) =
      R (-(n + 1)) + R (n + 1) := by
    unfold R δ
    linear_combination boundary_pair hab hb' s ha n - boundary_pair le_rfl ha' s ha n
  rw [heq]
  refine (norm_add_le _ _).trans ((add_le_add (logPhase.norm_integral_sub_le hab hneg hσ)
    (logPhase.norm_integral_sub_le hab hν hσ)).trans_eq ?_)
  rw [show -((n : ℝ) + 1) - δ / a = -(n + 1 + δ / a) by ring,
    neg_sq, abs_neg, abs_of_pos hp, abs_of_pos hm]
  ring

end FourierTransform
