/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Real.IntInterval
public import ReasLib.Analysis.Complex.RatBox

/-!
# Complex rectangles on an integer grid

An `IntBox` stores real and imaginary interval endpoints as integers. Dividing
by a common positive denominator gives a rational rectangle. The decidable
predicate `IntBox.MulCheck` compares four scaled integer bounds and certifies
that the decoded output rectangle encloses the rational product rectangle.
-/

@[expose] public section

/-- A complex rectangle specified by integer intervals for its real and imaginary coordinates. -/
abbrev IntBox := IntInterval × IntInterval

/-- Form an integer rectangle from its real and imaginary intervals. -/
abbrev IntBox.mk (re im : IntInterval) : IntBox := (re, im)

/-- The integer interval for the real coordinate. -/
abbrev IntBox.re (A : IntBox) : IntInterval := A.1

/-- The integer interval for the imaginary coordinate. -/
abbrev IntBox.im (A : IntBox) : IntInterval := A.2

/-- Divide the endpoints of both coordinate intervals by the same denominator `s` in the rationals. -/
def IntBox.toRat (A : IntBox) (s : ℤ) : RatBox :=
  ⟨A.re.toRat s, A.im.toRat s⟩

/-- The lower real product numerator, subtracting the upper imaginary-coordinate product
from the lower real-coordinate product. -/
def IntBox.mulReLower (A B : IntBox) : ℤ :=
  A.re.mulLower B.re - A.im.mulUpper B.im
/-- The upper real product numerator, subtracting the lower imaginary-coordinate product
from the upper real-coordinate product. -/
def IntBox.mulReUpper (A B : IntBox) : ℤ :=
  A.re.mulUpper B.re - A.im.mulLower B.im
/-- The lower imaginary product numerator, obtained by adding the two cross-product minima. -/
def IntBox.mulImLower (A B : IntBox) : ℤ :=
  A.re.mulLower B.im + A.im.mulLower B.re
/-- The upper imaginary product numerator, obtained by adding the two cross-product maxima. -/
def IntBox.mulImUpper (A B : IntBox) : ℤ :=
  A.re.mulUpper B.im + A.im.mulUpper B.re

/-- The four scaled integer inequalities certifying that `C` bounds the product of `A` and `B`. -/
def IntBox.MulCheck (A B C : IntBox) (s : ℤ) : Prop :=
  C.re.lower * s ≤ A.mulReLower B ∧ A.mulReUpper B ≤ C.re.upper * s ∧
  C.im.lower * s ≤ A.mulImLower B ∧ A.mulImUpper B ≤ C.im.upper * s

/-- Decide the multiplication check by comparing the four pairs of integer bounds. -/
instance IntBox.instDecidableMulCheck (A B C : IntBox) (s : ℤ) : Decidable (A.MulCheck B C s) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

/-- On a common positive grid, the lower real endpoint of the rational product
is the lower real numerator divided by the squared denominator. -/
theorem IntBox.mul_re_lower {s : ℤ} (hs : 0 < s) (A B : IntBox) :
    ((A.toRat s).mul (B.toRat s)).re.lower =
      (A.mulReLower B : ℚ) / ((s : ℚ) * s) := by
  change ((A.re.toRat s).mul (B.re.toRat s)).lower +
    -((A.im.toRat s).mul (B.im.toRat s)).upper = _
  rw [IntInterval.mul_lower hs, IntInterval.mul_upper hs, mulReLower, Int.cast_sub,
    sub_div, sub_eq_add_neg]

/-- On a common positive grid, the upper real endpoint of the rational product
is the upper real numerator divided by the squared denominator. -/
theorem IntBox.mul_re_upper {s : ℤ} (hs : 0 < s) (A B : IntBox) :
    ((A.toRat s).mul (B.toRat s)).re.upper =
      (A.mulReUpper B : ℚ) / ((s : ℚ) * s) := by
  change ((A.re.toRat s).mul (B.re.toRat s)).upper +
    -((A.im.toRat s).mul (B.im.toRat s)).lower = _
  rw [IntInterval.mul_upper hs, IntInterval.mul_lower hs, mulReUpper, Int.cast_sub,
    sub_div, sub_eq_add_neg]

/-- On a common positive grid, the lower imaginary endpoint of the rational product
is the lower imaginary numerator divided by the squared denominator. -/
theorem IntBox.mul_im_lower {s : ℤ} (hs : 0 < s) (A B : IntBox) :
    ((A.toRat s).mul (B.toRat s)).im.lower =
      (A.mulImLower B : ℚ) / ((s : ℚ) * s) := by
  change ((A.re.toRat s).mul (B.im.toRat s)).lower +
    ((A.im.toRat s).mul (B.re.toRat s)).lower = _
  rw [IntInterval.mul_lower hs, IntInterval.mul_lower hs]
  simp only [mulImLower, Int.cast_add, add_div]

/-- On a common positive grid, the upper imaginary endpoint of the rational product
is the upper imaginary numerator divided by the squared denominator. -/
theorem IntBox.mul_im_upper {s : ℤ} (hs : 0 < s) (A B : IntBox) :
    ((A.toRat s).mul (B.toRat s)).im.upper =
      (A.mulImUpper B : ℚ) / ((s : ℚ) * s) := by
  change ((A.re.toRat s).mul (B.im.toRat s)).upper +
    ((A.im.toRat s).mul (B.re.toRat s)).upper = _
  rw [IntInterval.mul_upper hs, IntInterval.mul_upper hs]
  simp only [mulImUpper, Int.cast_add, add_div]

private theorem IntBox.divide_grid_lower {s a b : ℤ} (hs : 0 < s) (h : a * s ≤ b) :
    (a : ℚ) / s ≤ (b : ℚ) / ((s : ℚ) * s) := by
  have hs' : (0 : ℚ) < s := by exact_mod_cast hs
  apply (div_le_div_iff₀ hs' (mul_pos hs' hs')).2
  have h' : (a : ℚ) * s ≤ b := by exact_mod_cast h
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_right h' hs'.le

private theorem IntBox.divide_grid_upper {s a b : ℤ} (hs : 0 < s) (h : a ≤ b * s) :
    (a : ℚ) / ((s : ℚ) * s) ≤ (b : ℚ) / s := by
  have hs' : (0 : ℚ) < s := by exact_mod_cast hs
  apply (div_le_div_iff₀ (mul_pos hs' hs') hs').2
  have h' : (a : ℚ) ≤ b * s := by exact_mod_cast h
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_right h' hs'.le

/-- On a positive common grid, the integer multiplication check implies the exact
rational inequalities enclosing the product rectangle in the decoded rectangle. -/
theorem IntBox.mulCheck_sound {s : ℤ} (hs : 0 < s) {A B C : IntBox}
    (h : A.MulCheck B C s) : (C.toRat s).Encloses ((A.toRat s).mul (B.toRat s)) := by
  unfold RatBox.Encloses
  rw [mul_re_lower hs, mul_re_upper hs, mul_im_lower hs, mul_im_upper hs]
  exact ⟨divide_grid_lower hs h.1, divide_grid_upper hs h.2.1,
    divide_grid_lower hs h.2.2.1, divide_grid_upper hs h.2.2.2⟩
