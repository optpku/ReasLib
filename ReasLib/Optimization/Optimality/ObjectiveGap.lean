/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.Extr

/-!
# Bounds on a composite objective gap

If a point globally minimizes the real-valued sum of two objectives, the difference
between the sum at any candidate and the minimum is nonnegative. A pointwise upper
bound on this difference therefore gives a two-sided bound on the gap at each candidate.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course*
  (2004), Chapter 6.
-/

public section

universe u

namespace ReasLib.Optimization.Optimality

variable {Q : Type u}

/-- If `xStar` globally minimizes the real-valued composite objective `f + Ψ` and `δ` bounds
the objective gap to `xStar` at every point, then at each `x` that gap is at most `δ x` and
is nonnegative. -/
theorem composite_gap_le_and_nonneg
    {f Ψ δ : Q → ℝ} {xStar x : Q}
    (hxStar : IsMinOn (f + Ψ) Set.univ xStar)
    (hdelta :
      ∀ y : Q, δ y ≥ (f y + Ψ y) - (f xStar + Ψ xStar)) :
    δ x ≥ (f x + Ψ x) - (f xStar + Ψ xStar) ∧
      0 ≤ (f x + Ψ x) - (f xStar + Ψ xStar) := by
  constructor
  · exact hdelta x
  · rw [isMinOn_univ_iff] at hxStar
    exact sub_nonneg.mpr (hxStar x)

end ReasLib.Optimization.Optimality
