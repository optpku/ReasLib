/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Basic.Real.Basic

/-!
# Coordinatewise sign vectors

The sign vector `sgn x` of a finite real vector has entries in `{−1, 1}`.
A coordinate receives `1` when it is nonnegative, including at zero,
and `−1` when it is strictly negative.

## References

* Amir Beck, *First-Order Methods in Optimization*, Chapter 1.
-/

@[expose] public section

section

variable {n : ℕ}

/-- The coordinatewise sign vector of `x : Fin n → ℝ` has entry `1` at each nonnegative
coordinate, including zero, and entry `-1` at each negative coordinate. -/
noncomputable def sgn (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ if 0 ≤ x i then 1 else -1

/-- The coordinates of `sgn x` are `1` on nonnegative entries of `x` and `-1` on negative ones. -/
@[simp] theorem sgn_apply (x : Fin n → ℝ) (i : Fin n) :
    sgn x i = if 0 ≤ x i then 1 else -1 :=
  rfl

end

end
