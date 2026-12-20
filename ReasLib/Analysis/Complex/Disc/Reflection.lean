/-
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Reflection in a disk

The denominator of a disk automorphism, the reflected linear factor
in a Blaschke product, and the image term of the Neumann kernel share
the same boundary identity.
-/

@[expose] public section
noncomputable section

open ComplexConjugate

namespace Complex.Disc

variable {a z : ℂ} {R : ℝ}

/-- The linear factor with its zero reflected across the circle of radius R. -/
def reflected (R : ℝ) (a z : ℂ) : ℂ := R - z * conj a / R

@[simp] theorem reflected_one (a z : ℂ) : reflected 1 a z = 1 - conj a * z := by
  simp [reflected, mul_comm]

theorem reflected_on_sphere (_hR : 0 < R) (hz : ‖z‖ = R) (a : ℂ) :
    reflected R a z = conj (z - a) * z / R := by
  rw [reflected, map_sub, sub_mul, ← normSq_eq_conj_mul_self, normSq_eq_norm_sq, hz, ofReal_pow]
  field_simp

theorem norm_reflected_on_sphere (hR : 0 < R) (hz : ‖z‖ = R) :
    ‖reflected R a z‖ = ‖z - a‖ := by
  rw [reflected_on_sphere hR hz, norm_div, norm_mul, norm_conj, norm_real,
    Real.norm_of_nonneg hR.le, hz, mul_div_cancel_right₀ _ hR.ne']

theorem reflected_re_pos (hR : 0 < R) (h : ‖a‖ * ‖z‖ < R ^ 2) :
    0 < (reflected R a z).re := by
  rw [reflected, sub_re, ofReal_re, sub_pos]
  refine (re_le_norm _).trans_lt ?_
  rw [norm_div, norm_mul, norm_conj, norm_real, Real.norm_of_nonneg hR.le,
    div_lt_iff₀ hR, mul_comm ‖z‖, ← sq]
  exact h

theorem reflected_ne_zero (ha : ‖a‖ < R) (hz : ‖z‖ ≤ R) : reflected R a z ≠ 0 := by
  have hp := (norm_nonneg a).trans_lt ha
  have h := reflected_re_pos hp
    (show ‖a‖ * ‖z‖ < R ^ 2 by rw [mul_comm, sq]; exact mul_lt_mul' hz ha (norm_nonneg _) hp)
  exact ne_zero_of_re_pos h

theorem one_sub_conj_mul_re_pos (h : ‖a‖ * ‖z‖ < 1) : 0 < (1 - conj a * z).re := by
  rw [← reflected_one]
  exact reflected_re_pos one_pos (by simpa)

theorem hasDerivAt_reflected (R : ℝ) (a z : ℂ) :
    HasDerivAt (reflected R a) (-conj a / R) z := by
  simpa [reflected, neg_div] using!
    ((((hasDerivAt_id' z).mul_const (conj a)).div_const (R : ℂ)).const_sub (R : ℂ))

theorem hasDerivAt_one_sub_conj_mul (a z : ℂ) :
    HasDerivAt (fun w ↦ 1 - conj a * w) (-conj a) z := by
  simpa only [show reflected 1 a = fun w ↦ 1 - conj a * w from funext (reflected_one a),
    ofReal_one, div_one] using hasDerivAt_reflected 1 a z

theorem logDeriv_sub (a z : ℂ) : logDeriv (fun w ↦ w - a) z = 1 / (z - a) := by
  rw [logDeriv_apply, deriv_sub_const, deriv_id'']

theorem logDeriv_reflected (ha : a ≠ 0) (hR : 0 < R) (z : ℂ) :
    logDeriv (reflected R a) z = 1 / (z - R ^ 2 / conj a) := by
  have ha' : conj a ≠ 0 := star_ne_zero.mpr ha
  have heq : reflected R a = fun w ↦ (-conj a / R) * (w - R ^ 2 / conj a) := by
    funext w
    unfold reflected
    field_simp
    ring
  rw [heq, logDeriv_const_mul (f := fun w ↦ w - R ^ 2 / conj a) z _
      (div_ne_zero (neg_ne_zero.mpr ha') (ofReal_ne_zero.mpr hR.ne')), logDeriv_sub]

/-- On the boundary the two radial logarithmic derivatives have
complementary real parts. -/
theorem radial_logDeriv_reflected (hR : 0 < R) (hz : ‖z‖ = R) (ha : z ≠ a) :
    (z / (z - a)).re + (logDeriv (reflected R a) z * z).re = 1 := by
  have hz' := norm_pos_iff.mp (hz.symm ▸ hR : 0 < ‖z‖)
  have he : logDeriv (reflected R a) z * z = -conj (a / (z - a)) := by
    rw [logDeriv_apply, (hasDerivAt_reflected R a z).deriv, reflected_on_sphere hR hz, map_div₀,
      div_div_div_cancel_right₀ (ofReal_ne_zero.mpr hR.ne'), div_mul_eq_mul_div,
      neg_mul, neg_div, mul_div_mul_right _ _ hz']
  rw [he, neg_re, conj_re, ← sub_eq_add_neg, ← sub_re, ← sub_div,
    div_self (sub_ne_zero.mpr ha), one_re]

end Complex.Disc
