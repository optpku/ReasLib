/-
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Complex.RealDeriv

/-!
# Derivatives of logarithmic norms

For complex curves the radial component of the velocity divided by the
radius is the real part of the logarithmic derivative.
-/

public section

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem hasStrictFDerivAt_log_norm {x : E} (hx : x ≠ 0) :
    HasStrictFDerivAt (fun y : E ↦ Real.log ‖y‖) ((‖x‖ ^ 2)⁻¹ • innerSL ℝ x) x := by
  have h := ((hasStrictFDerivAt_norm_sq x).log
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))).const_mul (1 / 2 : ℝ)
  convert h using 1
  · funext r
    rw [Real.log_pow]
    ring
  · ext v
    simp
    ring

theorem HasDerivAt.log_norm {f : ℝ → E} {v : E} {t : ℝ}
    (h : HasDerivAt f v t) (hne : f t ≠ 0) :
    HasDerivAt (fun r ↦ Real.log ‖f r‖) (⟪f t, v⟫_ℝ / ‖f t‖ ^ 2) t := by
  simpa only [smul_apply, innerSL_apply_apply, smul_eq_mul, div_eq_inv_mul]
    using! (hasStrictFDerivAt_log_norm hne).hasFDerivAt.comp_hasDerivAt t h

theorem HasDerivAt.log_norm_complex {f : ℝ → ℂ} {v : ℂ} {t : ℝ}
    (h : HasDerivAt f v t) (hne : f t ≠ 0) :
    HasDerivAt (fun r ↦ Real.log ‖f r‖) (v / f t).re t := by
  convert h.log_norm hne using 1
  simp only [real_inner_eq_re_inner ℂ, RCLike.inner_apply, RCLike.re_eq_complex_re,
    Complex.div_re, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.normSq_eq_norm_sq]
  ring

/-- Control log growth along a nonvanishing complex curve by the error
in a constant approximation to the radial logarithmic derivative. -/
theorem Convex.abs_log_norm_sub_le {S : Set ℝ} (hc : Convex ℝ S)
    {f v : ℝ → ℂ} {K a : ℝ} (hd : ∀ t ∈ S, HasDerivAt f (v t) t)
    (hn : ∀ t ∈ S, f t ≠ 0) (hb : ∀ t ∈ S, |(v t / f t).re - a| ≤ K)
    {x y : ℝ} (hx : x ∈ S) (hy : y ∈ S) :
    |Real.log ‖f y‖ - Real.log ‖f x‖ - (y - x) * a| ≤ K * |y - x| := by
  have he := hc.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht ↦ (((hd t ht).log_norm_complex (hn t ht)).sub
      ((hasDerivAt_id' t).mul_const a)).hasDerivWithinAt)
    (C := K) (fun t ht ↦ by simpa only [Real.norm_eq_abs, one_mul] using hb t ht) hx hy
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at he
  convert he using 2
  simp only [Pi.sub_apply]
  ring
