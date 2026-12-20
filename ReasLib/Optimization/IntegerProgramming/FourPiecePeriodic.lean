/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.SpecialFunctions.PeriodicExtension
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Periodic extensions of four-piece affine functions

Two affine formulas on `[0, 1)` define period-one functions by evaluation at
the fractional part of the input. Both rise on the first and third pieces and
fall on the second and fourth pieces for positive denominators. The formulas
use different interior breakpoints and third branches, with the half-shifted
form using `(u - 1 / 2) / (1 - f)` and the other using `u / (2 - f)`.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 6.3.1.
-/

@[expose] public section

namespace FourPiecePeriodic

/-- The period-one extension of the four-piece affine formula with third branch
`(u - 1 / 2) / (1 - f)`, obtained by evaluating on the fractional part in `[0, 1)`. -/
noncomputable def halfShift
    (t f : ℝ) : ℝ → ℝ :=
  onePeriodicExtension (fun u : ℝ ↦
    if _ : u ≤ 1 - f then
      u / (1 - f)
    else if _ : u ≤ 1 - f + (t / 2) / (1 - f + t) then
      (1 - u + t - f) / t
    else if _ : u ≤ 1 - (t / 2) / (1 - f + t) then
      (u - 1 / 2) / (1 - f)
    else
      (1 - u) / t)

/-- At any real argument `r`, `halfShift t f r` evaluates the four-piece affine formula
at `Int.fract r`. -/
theorem halfShift_apply (t f r : ℝ) :
    halfShift t f r =
      if Int.fract r ≤ 1 - f then
        Int.fract r / (1 - f)
      else if Int.fract r ≤ 1 - f + (t / 2) / (1 - f + t) then
        (1 - Int.fract r + t - f) / t
      else if Int.fract r ≤ 1 - (t / 2) / (1 - f + t) then
        (Int.fract r - 1 / 2) / (1 - f)
      else
        (1 - Int.fract r) / t :=
  rfl

/-- For `0 ≤ u < 1`, `halfShift t f u` agrees with the four-piece affine formula at `u`. -/
theorem halfShift_eq_on_Ico (t f u : ℝ) (hu0 : 0 ≤ u) (hu1 : u < 1) :
    halfShift t f u =
      if u ≤ 1 - f then
        u / (1 - f)
      else if u ≤ 1 - f + (t / 2) / (1 - f + t) then
        (1 - u + t - f) / t
      else if u ≤ 1 - (t / 2) / (1 - f + t) then
        (u - 1 / 2) / (1 - f)
      else
        (1 - u) / t := by
  rw [halfShift_apply, Int.fract_eq_self.mpr ⟨hu0, hu1⟩]

/-- For all real parameters `t` and `f`, `halfShift t f` has period one. -/
theorem halfShift_periodic
    (t f : ℝ) :
    Function.Periodic (halfShift t f) 1 :=
  onePeriodicExtension_periodic _

end FourPiecePeriodic

/-- The period-one extension of the four-piece affine formula with third branch
`u / (2 - f)`, obtained by evaluating on the fractional part in `[0, 1)`. -/
noncomputable def example_6_23_pi2
    (t f : ℝ) : ℝ → ℝ :=
  onePeriodicExtension (fun u : ℝ ↦
    if _ : u ≤ 1 - f then
      u / (1 - f)
    else if _ : u ≤ 1 - f + t / (2 - f + t) then
      (1 - u + t - f) / t
    else if _ : u ≤ 1 - t / (2 - f + t) then
      u / (2 - f)
    else
      (1 - u) / t)

/-- At any real argument `r`, the unshifted four-piece function evaluates its affine formula
at `Int.fract r`. -/
theorem example_6_23_pi2_apply (t f r : ℝ) :
    example_6_23_pi2 t f r =
      if Int.fract r ≤ 1 - f then
        Int.fract r / (1 - f)
      else if Int.fract r ≤ 1 - f + t / (2 - f + t) then
        (1 - Int.fract r + t - f) / t
      else if Int.fract r ≤ 1 - t / (2 - f + t) then
        Int.fract r / (2 - f)
      else
        (1 - Int.fract r) / t :=
  rfl

/-- For `0 ≤ u < 1`, the unshifted four-piece function agrees with its affine formula at `u`. -/
theorem example_6_23_pi2_eq_on_Ico (t f u : ℝ) (hu0 : 0 ≤ u) (hu1 : u < 1) :
    example_6_23_pi2 t f u =
      if u ≤ 1 - f then
        u / (1 - f)
      else if u ≤ 1 - f + t / (2 - f + t) then
        (1 - u + t - f) / t
      else if u ≤ 1 - t / (2 - f + t) then
        u / (2 - f)
      else
        (1 - u) / t := by
  rw [example_6_23_pi2_apply, Int.fract_eq_self.mpr ⟨hu0, hu1⟩]

/-- For all real parameters `t` and `f`, the unshifted four-piece function has period one. -/
theorem example_6_23_pi2_periodic
    (t f : ℝ) :
    Function.Periodic (example_6_23_pi2 t f) 1 :=
  onePeriodicExtension_periodic _

end
