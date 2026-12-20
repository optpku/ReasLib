/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiming Dai
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Real.RatInterval
import Mathlib.Tactic.SimpRw

/-!
# Interval arithmetic with integer endpoints

An integer endpoint pair represents a rational interval after division by a
common denominator. On a positive grid, the product bounds are the minimum
and maximum of the four integer endpoint products divided by the square of the
denominator.

The enclosure lemmas cover addition, negation, subtraction, integer scaling,
and list sums. Multiplying the common denominator by a positive integer
encloses the original value divided by that integer.
-/

@[expose] public section

/-- A pair of integer endpoints for interval arithmetic on a common grid.
Theorems that require a positive denominator state that condition explicitly. -/
abbrev IntInterval := ℤ × ℤ

/-- Form an integer interval from its lower and upper endpoints. -/
abbrev IntInterval.mk (lower upper : ℤ) : IntInterval := (lower, upper)

/-- The lower integer endpoint. -/
abbrev IntInterval.lower (A : IntInterval) : ℤ := A.1

/-- The upper integer endpoint. -/
abbrev IntInterval.upper (A : IntInterval) : ℤ := A.2

/-- Divide both integer endpoints by the common denominator `s` in the rationals. -/
def IntInterval.toRat (A : IntInterval) (s : ℤ) : RatInterval :=
  ⟨(A.lower : ℚ) / s, (A.upper : ℚ) / s⟩

/-- The minimum of the four products of endpoints from `A` and `B`. -/
def IntInterval.mulLower (A B : IntInterval) : ℤ :=
  min (min (A.lower * B.lower) (A.lower * B.upper))
    (min (A.upper * B.lower) (A.upper * B.upper))

/-- The maximum of the four products of endpoints from `A` and `B`. -/
def IntInterval.mulUpper (A B : IntInterval) : ℤ :=
  max (max (A.lower * B.lower) (A.lower * B.upper))
    (max (A.upper * B.lower) (A.upper * B.upper))

/-- On a common positive grid, the rational product has lower endpoint
given by the minimum integer endpoint product divided by the squared denominator. -/
theorem IntInterval.mul_lower {s : ℤ} (hs : 0 < s) (A B : IntInterval) :
    ((A.toRat s).mul (B.toRat s)).lower = (A.mulLower B : ℚ) / ((s : ℚ) * s) := by
  have hsq : 0 ≤ (s : ℚ) * s := mul_self_nonneg _
  simp only [toRat, RatInterval.mul, RatInterval.lower, RatInterval.upper, mulLower]
  simp_rw [div_mul_div_comm, min_div_div_right hsq]
  norm_cast

/-- On a common positive grid, the rational product has upper endpoint
given by the maximum integer endpoint product divided by the squared denominator. -/
theorem IntInterval.mul_upper {s : ℤ} (hs : 0 < s) (A B : IntInterval) :
    ((A.toRat s).mul (B.toRat s)).upper = (A.mulUpper B : ℚ) / ((s : ℚ) * s) := by
  have hsq : 0 ≤ (s : ℚ) * s := mul_self_nonneg _
  simp only [toRat, RatInterval.mul, RatInterval.lower, RatInterval.upper, mulUpper]
  simp_rw [div_mul_div_comm, max_div_div_right hsq]
  norm_cast

/-- The integer endpoint pair with both endpoints equal to zero. -/
def IntInterval.zero : IntInterval := ⟨0, 0⟩

/-- Add the lower endpoints and the upper endpoints separately. -/
def IntInterval.add (A B : IntInterval) : IntInterval :=
  ⟨A.lower + B.lower, A.upper + B.upper⟩

/-- Negate the integer endpoints and exchange their order. -/
def IntInterval.neg (A : IntInterval) : IntInterval := ⟨-A.upper, -A.lower⟩

/-- Subtract an integer interval by adding its negation. -/
def IntInterval.sub (A B : IntInterval) : IntInterval := A.add B.neg

/-- Multiply both endpoints by `c`, exchanging their order when `c` is negative. -/
def IntInterval.scale (c : ℤ) (A : IntInterval) : IntInterval :=
  if 0 ≤ c then ⟨c * A.lower, c * A.upper⟩ else ⟨c * A.upper, c * A.lower⟩

/-- Add the integer intervals in a list by a right fold starting from the zero pair. -/
def IntInterval.sum (boxes : List IntInterval) : IntInterval :=
  boxes.foldr IntInterval.add IntInterval.zero

/-- The zero endpoint pair converts to the rational point interval at zero for any denominator. -/
@[simp] theorem IntInterval.toRat_zero (s : ℤ) :
    IntInterval.zero.toRat s = RatInterval.point 0 := by
  apply congrArg₂ RatInterval.mk <;> simp [IntInterval.zero, toRat, RatInterval.point]

/-- Conversion at a common denominator commutes with endpointwise addition. -/
theorem IntInterval.toRat_add (A B : IntInterval) (s : ℤ) :
    (A.add B).toRat s = (A.toRat s).add (B.toRat s) := by
  apply congrArg₂ RatInterval.mk <;> simp [IntInterval.add, toRat, RatInterval.add, IntInterval.lower, IntInterval.upper, RatInterval.lower, RatInterval.upper, add_div]

/-- Conversion commutes with interval negation for any denominator. -/
theorem IntInterval.toRat_neg (A : IntInterval) (s : ℤ) :
    A.neg.toRat s = (A.toRat s).neg := by
  apply congrArg₂ RatInterval.mk <;> simp [IntInterval.neg, toRat, RatInterval.neg, IntInterval.lower, IntInterval.upper, RatInterval.lower, RatInterval.upper, neg_div]

/-- Conversion at a common denominator commutes with interval subtraction. -/
theorem IntInterval.toRat_sub (A B : IntInterval) (s : ℤ) :
    (A.sub B).toRat s = (A.toRat s).sub (B.toRat s) := by
  simp only [IntInterval.sub, toRat_add, toRat_neg, RatInterval.sub]

/-- Adding intervals that enclose `x` and `y` at a common denominator encloses `x + y`. -/
theorem IntInterval.contains_add {A B : IntInterval} {s : ℤ} {x y : ℝ}
    (hx : (A.toRat s).Contains x) (hy : (B.toRat s).Contains y) :
    ((A.add B).toRat s).Contains (x + y) := by
  rw [toRat_add]
  exact hx.add hy

/-- Negating an interval that encloses `x` encloses `-x` at the same denominator. -/
theorem IntInterval.contains_neg {A : IntInterval} {s : ℤ} {x : ℝ}
    (hx : (A.toRat s).Contains x) : (A.neg.toRat s).Contains (-x) := by
  rw [toRat_neg]
  exact hx.neg

/-- Subtracting intervals that enclose `x` and `y` at a common denominator encloses `x - y`. -/
theorem IntInterval.contains_sub {A B : IntInterval} {s : ℤ} {x y : ℝ}
    (hx : (A.toRat s).Contains x) (hy : (B.toRat s).Contains y) :
    ((A.sub B).toRat s).Contains (x - y) := by
  rw [toRat_sub]
  exact hx.sub hy

/-- Scaling the integer endpoints by `c` encloses the real product `(c : ℝ) * x`
at the same denominator whenever the original interval encloses `x`. -/
theorem IntInterval.contains_scale {A : IntInterval} {s : ℤ} {x : ℝ}
    (hx : (A.toRat s).Contains x) (c : ℤ) :
    ((IntInterval.scale c A).toRat s).Contains ((c : ℝ) * x) := by
  simp only [toRat, RatInterval.Contains, RatInterval.lower, RatInterval.upper,
    Rat.cast_div, Rat.cast_intCast] at hx ⊢
  by_cases hc : 0 ≤ c
  · have hc' : (0 : ℝ) ≤ c := by exact_mod_cast hc
    simp only [IntInterval.scale, ite_eq_left hc, IntInterval.lower, IntInterval.upper, Int.cast_mul]
    exact ⟨by simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left hx.1 hc',
      by simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left hx.2 hc'⟩
  · have hc' : (c : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge hc)
    simp only [IntInterval.scale, ite_eq_right hc, IntInterval.lower, IntInterval.upper, Int.cast_mul]
    exact ⟨by simpa only [mul_div_assoc] using mul_le_mul_of_nonpos_left hx.2 hc',
      by simpa only [mul_div_assoc] using mul_le_mul_of_nonpos_left hx.1 hc'⟩

/-- Summing intervals that enclose an aligned list of real values at a common
denominator encloses the sum of the values. -/
theorem IntInterval.contains_sum {s : ℤ} {boxes : List IntInterval} {values : List ℝ}
    (h : List.Forall₂ (fun I x ↦ (I.toRat s).Contains x) boxes values) :
    ((IntInterval.sum boxes).toRat s).Contains values.sum := by
  induction h with
  | nil => simpa only [IntInterval.sum, List.foldr_nil, toRat_zero,
      List.sum_nil, Rat.cast_zero] using RatInterval.contains_point 0
  | cons hx _ ih => exact contains_add hx ih

/-- If each interval `boxes i` encloses `values i` at denominator `s` for every
index in `l`, summing the mapped intervals encloses the sum of the mapped values. -/
theorem IntInterval.contains_sum_map {ι : Type*} (l : List ι)
    (boxes : ι → IntInterval) (values : ι → ℝ) (s : ℤ)
    (h : ∀ i ∈ l, ((boxes i).toRat s).Contains (values i)) :
    ((IntInterval.sum (l.map boxes)).toRat s).Contains (l.map values).sum := by
  induction l with
  | nil => simpa only [List.map_nil, IntInterval.sum, List.foldr_nil, toRat_zero,
      List.sum_nil, Rat.cast_zero] using RatInterval.contains_point 0
  | cons i l ih =>
    exact contains_add (h i List.mem_cons_self)
      (ih (fun j hj ↦ h j (List.mem_cons_of_mem i hj)))

/-- Enlarging the common denominator by a positive integer divides the enclosed real value. -/
theorem IntInterval.contains_divisor {A : IntInterval} {s : ℤ} {x : ℝ}
    (hx : (A.toRat s).Contains x) (k : ℤ) (hk : 0 < k) :
    (A.toRat (k * s)).Contains (x / (k : ℝ)) := by
  simp only [toRat, RatInterval.Contains, RatInterval.lower, RatInterval.upper,
    Rat.cast_div, Rat.cast_intCast] at hx ⊢
  have hk' : (0 : ℝ) ≤ k := (by exact_mod_cast hk : (0 : ℝ) < k).le
  constructor
  · simpa only [Int.cast_mul, div_eq_mul_inv, mul_inv_rev, mul_assoc,
      mul_comm, mul_left_comm] using div_le_div_of_nonneg_right hx.1 hk'
  · simpa only [Int.cast_mul, div_eq_mul_inv, mul_inv_rev, mul_assoc,
      mul_comm, mul_left_comm] using div_le_div_of_nonneg_right hx.2 hk'
