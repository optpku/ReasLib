/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Complex.RatBox
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith

/-!
# Rational enclosures for trigonometric half-angles

For an angle in `[0, π]`, both half-angle coordinates are nonnegative.
A rational interval enclosing the original cosine gives intervals for
the radicands `(1 + cos t) / 2` and `(1 - cos t) / 2`. A decidable
square-root check certifies that a proposed rational rectangle encloses
the cosine and sine of the half-angle.
-/

@[expose] public section

namespace RatBox

/-- Interval for half of one plus the real coordinate. -/
def halfCosInput (B : RatBox) : RatInterval := ((RatInterval.point 1).add B.re).half
/-- Interval for half of one minus the real coordinate. -/
def halfSinInput (B : RatBox) : RatInterval := ((RatInterval.point 1).sub B.re).half

/-- Check the proposed cosine and sine intervals against the two half-angle radicands. -/
def HalfAngleCheck (A B : RatBox) : Prop :=
  RatInterval.SqrtCheck (halfCosInput A) B.re ∧ RatInterval.SqrtCheck (halfSinInput A) B.im

/-- Decide both square-root checks for the proposed half-angle rectangle. -/
instance instDecidableHalfAngleCheck (A B : RatBox) : Decidable (HalfAngleCheck A B) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- For an angle in `[0, π]`, a cosine enclosure and the two square checks enclose
the cosine and sine of its half-angle on the positive branch. -/
theorem halfAngleCheck_sound {A B : RatBox} {t : ℝ}
    (ht0 : 0 ≤ t) (htπ : t ≤ Real.pi)
    (ht : A.re.Contains (Real.cos t)) (h : HalfAngleCheck A B) :
    B.re.Contains (Real.cos (t / 2)) ∧ B.im.Contains (Real.sin (t / 2)) := by
  constructor
  · rw [Real.cos_half (by linarith [Real.pi_pos]) htπ]
    apply RatInterval.sqrtCheck_sound _ h.1
    simpa only [halfCosInput, Rat.cast_one] using ((RatInterval.contains_point 1).add ht).half
  · rw [Real.sin_half_eq_sqrt ht0 (by linarith [Real.pi_pos])]
    apply RatInterval.sqrtCheck_sound _ h.2
    simpa only [halfSinInput, Rat.cast_one] using ((RatInterval.contains_point 1).sub ht).half

end RatBox
