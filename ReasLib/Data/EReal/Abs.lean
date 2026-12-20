/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Min Cui, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.EReal.Inv

/-!
# Positive and negative parts of extended reals

The positive and negative parts of an extended-real-valued function are
defined pointwise by `max (f x) 0` and `max (-f x) 0`. After conversion to
`ℝ≥0∞`, each part is bounded by the absolute value and their sum equals it.
These identities support the decomposition of the Lebesgue integral into
its positive and negative contributions.

## References

* Terence Tao, *Analysis II* (2022), Section 8.3.
-/

@[expose] public section

namespace EReal

/-- The positive part of an extended-real-valued function is its pointwise maximum with zero. -/
noncomputable def positivePart {Ω : Type*} (f : Ω → EReal) : Ω → EReal :=
  fun x => max (f x) 0

/-- The negative part of an extended-real-valued function is the pointwise maximum of its negation with zero. -/
noncomputable def negativePart {Ω : Type*} (f : Ω → EReal) : Ω → EReal :=
  fun x => max (-f x) 0

/-- The positive part evaluated at a point is the maximum of the value and zero. -/
theorem positivePart_apply {Ω : Type*} (f : Ω → EReal) (x : Ω) :
    positivePart f x = max (f x) 0 := rfl

/-- The negative part evaluated at a point is the maximum of the negated value and zero. -/
theorem negativePart_apply {Ω : Type*} (f : Ω → EReal) (x : Ω) :
    negativePart f x = max (-f x) 0 := rfl

/-- The nonnegative part of an extended real, converted to ENNReal, is bounded by its absolute value. -/
lemma positivePart_toENNReal_le_abs
    (z : EReal) :
    (max z 0).toENNReal ≤ EReal.abs z := by
  cases z with
  | bot => simp
  | top => simp
  | coe a =>
      by_cases ha : a ≤ 0
      · have haE : (a : EReal) ≤ 0 := by
          exact_mod_cast ha
        have hmax : max (a : EReal) 0 = 0 := max_eq_right haE
        simp [EReal.abs_def, hmax]
      · have hnonneg : 0 ≤ a := le_of_not_ge ha
        simp [EReal.abs_def, hnonneg, abs_of_nonneg hnonneg]

/-- The nonnegative part of the negation of an extended real, converted to ENNReal, is bounded by its absolute value. -/
lemma negativePart_toENNReal_le_abs
    (z : EReal) :
    (max (-z) 0).toENNReal ≤ EReal.abs z := by
  simpa [EReal.abs_neg] using _root_.EReal.positivePart_toENNReal_le_abs (-z)

/-- The absolute value of an extended real is the sum of its nonnegative positive and negative parts in ENNReal. -/
lemma abs_eq_positivePart_add_negativePart
    (z : EReal) :
    EReal.abs z = (max z 0).toENNReal + (max (-z) 0).toENNReal := by
  cases z with
  | bot => simp
  | top => simp
  | coe a =>
      by_cases ha : 0 ≤ a
      · simp [EReal.abs_def, ha, abs_of_nonneg ha]
      · have hle : a ≤ 0 := le_of_not_ge ha
        simp [EReal.abs_def, hle, abs_of_nonpos hle]

end EReal
