/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.Set.Basic
public import Mathlib.Algebra.Order.Group.Abs

/-!
# Set-valued hard thresholding

The operator `hard_thresholding a` compares the absolute value of an input
in a linearly ordered additive group with the threshold `a`. It returns
zero below the threshold and the input above it. At equality both values
belong to the output set.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 6.
-/

@[expose] public section

variable {α : Type*} [AddGroup α] [LinearOrder α]

/-- The hard-thresholding operator with threshold `a` sends `s` to `{0}` when
`|s| < a`, to `{s}` when `a < |s|`, and to `{0, s}` on the threshold `|s| = a`. -/
public def hard_thresholding (a : α) : α → Set α :=
  fun s ↦
    if |s| < a then
      {0}
    else if a < |s| then
      {s}
    else
      {0, s}

/-- Evaluating the hard-thresholding operator gives its defining three-branch set-valued formula. -/
@[simp] public theorem hard_thresholding_apply (a s : α) :
    hard_thresholding a s = if |s| < a then {0} else if a < |s| then {s} else {0, s} :=
  rfl

/-- Hard thresholding returns only `0` below the threshold. -/
public theorem hard_thresholding_of_abs_lt {a s : α} (h : |s| < a) :
    hard_thresholding a s = {0} := by
  simp [hard_thresholding, h]

/-- Hard thresholding returns only `s` above the threshold. -/
public theorem hard_thresholding_of_lt_abs {a s : α} (h : a < |s|) :
    hard_thresholding a s = {s} := by
  simp [hard_thresholding, h, not_lt_of_gt h]

/-- Hard thresholding returns both `0` and `s` exactly on the threshold. -/
public theorem hard_thresholding_of_abs_eq {a s : α} (h : |s| = a) :
    hard_thresholding a s = {0, s} := by
  simp [hard_thresholding, h]

end
