/-
Source: https://github.com/openai/math
Integration reference: https://github.com/qinz1yang/differential-geometry
-/

/-
Adapted from the OpenAI Navier–Stokes formalization in openai/math at
adc7f1241b42e322a6451854ab7e4b4c146bf78a (Apache 2.0).
-/
module

public import ReasLib.Analysis.SpecialFunctions.SmoothTransition.Glue
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Convert
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Sharp Lipschitz constant of the smooth transition -/

public section

open scoped ContDiff

namespace Real

/-- The second-order lower bound for the even part of the exponential. -/
theorem two_add_sq_le_exp_add_exp_neg (x : ℝ) :
    2 + x ^ 2 ≤ exp x + exp (-x) := by
  have h (y : ℝ) : y ^ 2 ≤ sinh y ^ 2 := by
    rcases le_total 0 y with hy | hy
    · exact pow_le_pow_left₀ hy (self_le_sinh_iff.mpr hy) _
    · nlinarith [sinh_le_self_iff.mpr hy]
  have he := cosh_two_mul (x / 2)
  rw [mul_div_cancel₀ _ two_ne_zero, cosh_eq] at he
  nlinarith [cosh_sq_sub_sinh_sq (x / 2), h (x / 2)]

namespace smoothTransition

theorem hasDerivAt (x : ℝ) :
    HasDerivAt smoothTransition
      ((expNegInvGlue x * expNegInvGlue (1 - x) * (x⁻¹ ^ 2 + (1 - x)⁻¹ ^ 2)) /
        (expNegInvGlue x + expNegInvGlue (1 - x)) ^ 2) x := by
  exact ((expNegInvGlue.hasDerivAt x).div (expNegInvGlue.hasDerivAt_denom x)
    (pos_denom x).ne').congr_deriv (by simp only [expNegInvGlue.denom, expNegInvGlue.invPowMul]; ring)

theorem deriv_eq (x : ℝ) :
    deriv smoothTransition x =
      (expNegInvGlue x * expNegInvGlue (1 - x) * (x⁻¹ ^ 2 + (1 - x)⁻¹ ^ 2)) /
        (expNegInvGlue x + expNegInvGlue (1 - x)) ^ 2 := (hasDerivAt x).deriv

theorem deriv_zero_of_nonpos {x : ℝ} (hx : x ≤ 0) : deriv smoothTransition x = 0 := by
  simp [deriv_eq, expNegInvGlue.zero_of_nonpos hx]

theorem deriv_zero_of_one_le {x : ℝ} (hx : 1 ≤ x) : deriv smoothTransition x = 0 := by
  simp [deriv_eq, expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr hx)]

/-- For reciprocal distances a and b from the two endpoints, a b = a + b.
The quadratic lower bound for the exponential controls both poles at once. -/
private theorem ratio_le_two (a b : ℝ) (hab : a * b = a + b) :
    exp (-a) * exp (-b) * (a ^ 2 + b ^ 2) / (exp (-a) + exp (-b)) ^ 2 ≤ 2 := by
  have hp : a ^ 2 + b ^ 2 ≤ 2 * (4 + (a - b) ^ 2) := by
    nlinarith [sq_nonneg (a + b - 4), sq_nonneg (a - b)]
  have hs : a ^ 2 + b ^ 2 ≤ 2 * (2 + (exp (a - b) + exp (-(a - b)))) := by
    linarith [two_add_sq_le_exp_add_exp_neg (a - b)]
  rw [div_le_iff₀ (by positivity : 0 < (exp (-a) + exp (-b)) ^ 2)]
  refine (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ exp (-a) * exp (-b))).trans_eq ?_
  rw [neg_sub, show a - b = -b - -a by ring, show b - a = -a - -b by ring,
    exp_sub, exp_sub]
  field_simp
  ring

/-- Sharp uniform derivative bound, attained at the midpoint. -/
theorem deriv_le_two (x : ℝ) : deriv smoothTransition x ≤ 2 := by
  rcases le_or_gt x 0 with h | h
  · rw [deriv_zero_of_nonpos h]; norm_num
  rcases le_or_gt 1 x with h' | h'
  · rw [deriv_zero_of_one_le h']; norm_num
  have h₁ := sub_pos.mpr h'
  rw [deriv_eq, show expNegInvGlue x = exp (-x⁻¹) by simp [expNegInvGlue, h],
    show expNegInvGlue (1 - x) = exp (-(1 - x)⁻¹) by simp [expNegInvGlue, h']]
  exact ratio_le_two _ _ (by field_simp; ring)

theorem abs_deriv_le_two (x : ℝ) : |deriv smoothTransition x| ≤ 2 := by
  have h₀ : 0 ≤ deriv smoothTransition x := by
    rw [deriv_eq]
    have := expNegInvGlue.nonneg x
    have := expNegInvGlue.nonneg (1 - x)
    positivity
  rw [abs_of_nonneg h₀]
  exact deriv_le_two x

theorem lipschitzWith : LipschitzWith 2 smoothTransition :=
  lipschitzWith_of_nnnorm_deriv_le
    ((smoothTransition.contDiff (n := 1)).differentiable (by simp)) fun x => by
      apply NNReal.coe_le_coe.mp
      simpa using (show ‖deriv smoothTransition x‖ ≤ (2 : ℝ) from
        (Real.norm_eq_abs _).trans_le (abs_deriv_le_two x))

theorem deriv_pos {x : ℝ} (hx : 0 < x) (hx' : x < 1) : 0 < deriv smoothTransition x := by
  rw [deriv_eq]
  have := expNegInvGlue.pos_of_pos hx
  have := expNegInvGlue.pos_of_pos (sub_pos.mpr hx')
  positivity

theorem strictMonoOn : StrictMonoOn smoothTransition (Set.Icc 0 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) smoothTransition.continuous.continuousOn
  rw [interior_Icc]
  exact fun _ hx => deriv_pos hx.1 hx.2

theorem one_sub (x : ℝ) : Real.smoothTransition (1 - x) = 1 - Real.smoothTransition x := by
  unfold Real.smoothTransition
  rw [sub_sub_cancel, add_comm (expNegInvGlue (1 - x)) (expNegInvGlue x)]
  field_simp [(pos_denom x).ne']
  ring

/-- The comparison point lies in the interior, but the other argument can lie
on either constant part of the transition. -/
theorem lt_iff_lt_of_mem_Ioo_right {x y : ℝ} (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
    smoothTransition x < smoothTransition y ↔ x < y := by
  refine ⟨fun h => lt_of_not_ge fun h' => h.not_ge (smoothTransition.monotone h'), fun h => ?_⟩
  rcases le_total 0 x with hx | hx
  · exact strictMonoOn ⟨hx, (h.trans hy.2).le⟩ ⟨hy.1.le, hy.2.le⟩ h
  · exact (smoothTransition.monotone hx).trans_lt (strictMonoOn ⟨le_rfl, zero_le_one⟩ ⟨hy.1.le, hy.2.le⟩ hy.1)

theorem lt_iff_lt_of_mem_Ioo_left {x y : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    smoothTransition x < smoothTransition y ↔ x < y := by
  have hx' : 1 - x ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hx.2, sub_lt_self _ hx.1⟩
  simpa only [one_sub, sub_lt_sub_iff_left] using
    lt_iff_lt_of_mem_Ioo_right (x := 1 - y) hx'

@[simp] theorem half : Real.smoothTransition ((2 : ℝ)⁻¹) = (2 : ℝ)⁻¹ := by
  have h := one_sub (2 : ℝ)⁻¹
  rw [show (1 : ℝ) - (2 : ℝ)⁻¹ = (2 : ℝ)⁻¹ by norm_num] at h
  linarith

theorem eq_half_iff {x : ℝ} : Real.smoothTransition x = (2 : ℝ)⁻¹ ↔ x = (2 : ℝ)⁻¹ := by
  have hh : (2 : ℝ)⁻¹ ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
  refine ⟨fun h => ?_, fun h => by rw [h, half]⟩
  rcases lt_trichotomy x (2 : ℝ)⁻¹ with hlt | he | hgt
  · exact False.elim (((lt_iff_lt_of_mem_Ioo_right hh).mpr hlt).ne (h.trans half.symm))
  · exact he
  · exact False.elim (((lt_iff_lt_of_mem_Ioo_left hh).mpr hgt).ne (half.trans h.symm))

theorem hasDerivAt_half : HasDerivAt Real.smoothTransition 2 ((2 : ℝ)⁻¹) := by
  refine (smoothTransition.hasDerivAt _).congr_deriv ?_
  have hp := (expNegInvGlue.pos_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)).ne'
  rw [show (1 : ℝ) - (2 : ℝ)⁻¹ = (2 : ℝ)⁻¹ by norm_num]
  field_simp
  ring

@[simp] theorem deriv_half : deriv Real.smoothTransition ((2 : ℝ)⁻¹) = 2 :=
  hasDerivAt_half.deriv

theorem isGreatest_range_deriv : IsGreatest (Set.range (deriv smoothTransition)) 2 :=
  ⟨⟨_, deriv_half⟩, by rintro _ ⟨x, rfl⟩; exact deriv_le_two x⟩

theorem hasCompactSupport_deriv : HasCompactSupport (deriv smoothTransition) := by
  apply HasCompactSupport.of_support_subset_isCompact (K := Set.Icc (0 : ℝ) 1) isCompact_Icc
  exact fun _ ht => ⟨(lt_of_not_ge fun h => ht (deriv_zero_of_nonpos h)).le,
    (lt_of_not_ge fun h => ht (deriv_zero_of_one_le h)).le⟩

end smoothTransition
end Real
