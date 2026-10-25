/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
-/

module

public import Mathlib.Data.Real.Basic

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
