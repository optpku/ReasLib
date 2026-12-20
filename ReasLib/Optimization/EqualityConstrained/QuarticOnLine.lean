/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Order.LocalExtr
import Mathlib.Tactic

/-!
# A quartic objective on an affine line

Substituting `y = t - x` restricts `8 * x ^ 4 - y ^ 4` to the line `x + y = t`.
The resulting objective gap at `x = -t` factors as
`(x + t) ^ 2 * (6 * (x - t) ^ 2 + (x + t) ^ 2)`. This factorization proves
global minimality and strict inequality at every other point of the line.
-/

@[expose] public section

namespace EqualityConstrained.QuarticOnLine

/-- Restrict the objective `8 x⁴ − y⁴` to the line `x + y = t`. -/
def reduced (t x : ℝ) : ℝ := 8 * x ^ 4 - (t - x) ^ 4

/-- A sum-of-squares certificate for the objective gap at the optimizer. -/
theorem gap (t x : ℝ) :
    reduced t x - reduced t (-t) =
      (x + t) ^ 2 * (6 * (x - t) ^ 2 + (x + t) ^ 2) := by
  unfold reduced
  ring

/-- The reduced objective attains its global minimum at `-t`. -/
theorem isMinOn_neg (t : ℝ) : IsMinOn (reduced t) Set.univ (-t) := by
  apply isMinOn_iff.mpr
  intro x _
  apply sub_nonneg.mp
  rw [gap]
  positivity

/-- Every point other than `-t` has strictly larger objective. -/
theorem lt_of_ne (t x : ℝ) (hx : x ≠ -t) : reduced t (-t) < reduced t x := by
  apply sub_pos.mp
  rw [gap]
  have h : 0 < (x + t) ^ 2 := sq_pos_of_ne_zero (by intro heq; apply hx; linarith)
  exact mul_pos h (add_pos_of_nonneg_of_pos (by positivity) h)

end EqualityConstrained.QuarticOnLine
