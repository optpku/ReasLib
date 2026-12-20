/-
Project repository: https://github.com/optpku/ReasLib
-/

import Mathlib.Analysis.MellinTransform

/-!
# Bounds for Mellin transforms from support and mass

Control of the mass with respect to `dx / x` and an upper bound for
the support give a uniform bound on every vertical line in the closed
right half-plane.
-/

open Complex MeasureTheory Set

/-- The absolute moment controls the complex moment. -/
theorem norm_integral_mul_cpow_le {f : ℝ → ℂ} {B : ℝ} {s : ℂ}
    (hf : IntegrableOn f (Ioi 0))
    (hs : 0 ≤ s.re) (hb : ∀ x > 0, f x ≠ 0 → x ≤ B) :
    ‖∫ x : ℝ in Ioi 0, f x * (x : ℂ) ^ s‖ ≤ (∫ x in Ioi 0, ‖f x‖) * B ^ s.re := by
  rw [← integral_mul_const]
  refine norm_integral_le_of_norm_le (hf.norm.mul_const _) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [Complex.norm_mul, norm_cpow_eq_rpow_re_of_pos hx]
  by_cases hz : f x = 0
  · simp [hz]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (le_of_lt hx) (hb x hx hz) hs)
    (norm_nonneg _)

/-- A mass bound uniform in the imaginary part of the Mellin parameter. -/
theorem norm_mellin_le_of_support {f : ℝ → ℂ} {B : ℝ} {s : ℂ}
    (hf : IntegrableOn (fun x ↦ f x / x) (Ioi 0))
    (hs : 0 ≤ s.re) (hb : ∀ x > 0, f x ≠ 0 → x ≤ B) :
    ‖mellin f s‖ ≤ (∫ x : ℝ in Ioi 0, ‖f x / x‖) * B ^ s.re := by
  have he : mellin f s = ∫ x : ℝ in Ioi 0, f x / x * (x : ℂ) ^ s := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    dsimp only
    rw [smul_eq_mul, Complex.cpow_sub _ _ (ofReal_ne_zero.mpr (ne_of_gt hx)), cpow_one]
    ring
  rw [he]
  exact norm_integral_mul_cpow_le hf hs fun x hx h ↦ hb x hx (left_ne_zero_of_mul
    (by simpa only [div_eq_mul_inv] using h : f x * (x : ℂ)⁻¹ ≠ 0))

/-- A nonnegative kernel of mass one has Mellin transform bounded by the
corresponding power of the upper endpoint of its support. -/
theorem norm_mellin_le_of_mass_one {ν : ℝ → ℝ} {B : ℝ} {s : ℂ}
    (hp : ∀ x > 0, 0 ≤ ν x) (hm : ∫ x in Ioi 0, ν x / x = 1)
    (hs : 0 ≤ s.re) (hb : ∀ x > 0, ν x ≠ 0 → x ≤ B) :
    ‖mellin (fun x ↦ (ν x : ℂ)) s‖ ≤ B ^ s.re := by
  have hi : IntegrableOn (fun x ↦ ν x / x) (Ioi 0) := by
    by_contra h
    rw [integral_undef h] at hm
    exact zero_ne_one hm
  have he : ∫ x : ℝ in Ioi 0, ‖(ν x : ℂ) / x‖ = 1 := by
    rw [← hm]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    dsimp only
    rw [← ofReal_div, norm_real, Real.norm_of_nonneg (div_nonneg (hp x hx) (le_of_lt hx))]
  exact (norm_mellin_le_of_support (f := fun x ↦ (ν x : ℂ))
    (by simpa only [IntegrableOn, ← Complex.ofReal_div] using! hi.integrable.ofReal) hs
    (fun x hx h ↦ hb x hx (by simpa using h))).trans (by rw [he, one_mul])
