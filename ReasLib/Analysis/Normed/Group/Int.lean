/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Normed.Group.Int

/-!
# Norms of integers in the reals

A nonzero integer, viewed as a real number, has norm at least one. The bound
follows by identifying the norm of the cast with the integer's natural
absolute value.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*,
  Section 9.5.
-/

public section

namespace Int

/-- A nonzero integer cast to `ℝ` has norm at least `1`. -/
lemma one_le_norm_cast_real (z : ℤ) (hz : z ≠ 0) :
    (1 : ℝ) ≤ ‖(z : ℝ)‖ := by
  -- Convert the nonzero integer to its positive natural absolute value.
  have hnatAbs_pos : 0 < Int.natAbs z := Int.natAbs_pos.mpr hz
  have hnatAbs_ge : 1 ≤ Int.natAbs z := Nat.succ_le_of_lt hnatAbs_pos
  have hcast : (1 : ℝ) ≤ (Int.natAbs z : ℝ) := by
    exact_mod_cast hnatAbs_ge
  simpa [Int.norm_cast_real, Nat.cast_natAbs] using hcast

end Int
