/-
Copyright (c) 2026 Wanli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wanli Ma
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# The unit-periodic square wave

The complex-valued function `Complex.squareWave` is one on the first half
of each unit interval and zero on the second half. The midpoint belongs to
the zero part. The definition uses the fractional part of the argument,
which is invariant under translation by one.

## References

* Terence Tao, *Analysis II*, Section 5.1.
-/

@[expose] public section

namespace Complex

/-- The square wave is one when the fractional part of its real argument is less than
one half, and zero otherwise. -/
noncomputable def squareWave : ℝ → ℂ :=
  fun x => if Int.fract x < (1 / 2 : ℝ) then 1 else 0

/-- The square wave is given by the strict fractional-part cutoff at one half. -/
theorem squareWave_apply (x : ℝ) :
    squareWave x = if Int.fract x < (1 / 2 : ℝ) then (1 : ℂ) else 0 := rfl

/-- The square wave has period one. -/
theorem squareWave_periodic : Function.Periodic squareWave 1 := by
  intro x
  simp only [squareWave_apply, Int.fract_add_one]

end Complex

end
