/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.Extr

/-!
# Objective gaps and global minima

If `xStar` globally minimizes a real-valued objective `f`, then the gap from
`f (x hatK)` to the minimum is at least the difference between `f (x hatK)`
and `f (x (N + 1))`. The bound follows by comparing the minimum with the
objective value at `x (N + 1)`.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course*,
  Chapter 4.
-/

public section

universe u

namespace IsMinOn

/-- If `xStar` globally minimizes `f`, the objective gap from `x hatK` to `xStar`
is at least the gap from `x hatK` to `x (N + 1)`. -/
theorem next_iterate_gap_le_gap_to_min
    {E : Type u} (f : E → ℝ) (x : ℕ → E) (xStar : E) (N hatK : ℕ)
    (hxStar : IsMinOn f Set.univ xStar) :
    f (x hatK) - f xStar ≥ f (x hatK) - f (x (N + 1)) := by
  have hxStar_le : f xStar ≤ f (x (N + 1)) := (isMinOn_univ_iff.mp hxStar) (x (N + 1))
  exact sub_le_sub_left hxStar_le (f (x hatK))

end IsMinOn
