/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Complex.Circle

/-!
# Normalization onto the unit circle

Dividing a nonzero complex number `z` by its norm gives a point of the unit
circle. This normalization preserves products and leaves powers of unit
complex numbers unchanged. Applied pointwise to a continuous nowhere-zero
complex-valued function, it gives a continuous map to the circle.
-/

public section

/-- Dividing a nonzero complex number by its norm produces a complex number of norm one. -/
theorem Complex.norm_div_norm_eq_one (z : ℂ) (hz : z ≠ 0) :
    ‖z / (‖z‖ : ℂ)‖ = 1 := by
  rw [norm_div, Complex.norm_of_nonneg (norm_nonneg z)]
  exact div_self (norm_ne_zero_iff.2 hz)

namespace Circle

/-- The normalized value `z / ‖z‖` of a nonzero complex number as a point of the unit circle. -/
@[expose] noncomputable def normalize (z : ℂ) (hz : z ≠ 0) : Circle where
  val := z / ‖z‖
  property := mem_sphere_zero_iff_norm.2 (Complex.norm_div_norm_eq_one z hz)

/-- Equal nonzero complex numbers have equal normalizations on the unit circle. -/
theorem normalize_congr {z w : ℂ} (hzw : z = w) (hz : z ≠ 0) (hw : w ≠ 0) :
    normalize z hz = normalize w hw := by
  subst w
  rfl

/-- Pointwise normalization of a continuous, nowhere-zero complex-valued function is continuous
as a map to the unit circle. -/
theorem continuous_normalize_comp {X : Type*} [TopologicalSpace X] {g : X → ℂ}
    (hg : Continuous g) (hnz : ∀ x, g x ≠ 0) :
    Continuous fun x ↦ normalize (g x) (hnz x) := by
  have hnorm : Continuous fun x ↦ (‖g x‖ : ℂ) :=
    Complex.continuous_ofReal.comp hg.norm
  have hdiv : Continuous fun x ↦ g x / (‖g x‖ : ℂ) :=
    hg.div hnorm fun x ↦ Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hnz x))
  exact hdiv.subtype_mk fun x ↦ mem_sphere_zero_iff_norm.2
    (Complex.norm_div_norm_eq_one (g x) (hnz x))

/-- Normalization is multiplicative on nonzero complex numbers. -/
theorem normalize_mul (x a : ℂ) (hx : x ≠ 0) (ha : a ≠ 0) :
    Circle.normalize (x * a) (mul_ne_zero hx ha) =
      Circle.normalize x hx * Circle.normalize a ha := by
  -- Reduce the equality in `Circle` to the corresponding equality in `ℂ`.
  apply Subtype.ext
  change x * a / ‖x * a‖ = (x / ‖x‖) * (a / ‖a‖)
  rw [norm_mul, Complex.ofReal_mul, div_mul_div_comm]

/-- Normalizing a natural power of a unit complex number recovers the same power in the circle. -/
theorem normalize_pow_coe (z : Circle) (n : ℕ) :
    Circle.normalize ((z : ℂ) ^ n) (pow_ne_zero n z.coe_ne_zero) = z ^ n := by
  -- Compare the two points of `Circle` through their underlying complex numbers.
  apply Subtype.ext
  change (z : ℂ) ^ n / ‖(z : ℂ) ^ n‖ = ((z ^ n : Circle) : ℂ)
  rw [Circle.coe_pow, norm_pow, Circle.norm_coe, one_pow, Complex.ofReal_one, div_one]

end Circle
