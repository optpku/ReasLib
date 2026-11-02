/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
-/

/- Subdifferential API; see docs/subdifferential.md for representation and topology conventions. -/
module

public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Data.Real.Sign
public import ReasLib.Analysis.Convex.Subdifferential.Within.Calculus
public import ReasLib.Analysis.Convex.Subdifferential.Within.InnerProduct

@[expose] public section

section

open Set InnerProductSpace

/- The subdifferential of the absolute value has an interval at zero and the sign elsewhere. -/
theorem innerProductSubdifferentialAt_abs (x : ℝ) :
    innerProductSubdifferentialAt abs x = if x=0 then Icc (-1) 1 else {Real.sign x} := by
  classical
  by_cases hx : x=0
  · subst x
    simp only [ite_true]
    ext z
    rw [mem_innerProductSubdifferentialAt_iff]
    change toDualMap ℝ ℝ z ∈ strongDualSubdifferential (fun y : ℝ => (‖y‖ : EReal)) 0 ↔ _
    rw [mem_strongDualSubdifferential_norm_zero_iff]
    simpa only [(toDualMap ℝ ℝ).norm_map,Real.norm_eq_abs,mem_Icc] using (abs_le (a:=z) (b:=1))
  · rw [if_neg hx,← innerProductSubdifferentialWithinAt_univ]
    have hd : HasGradientAt abs (Real.sign x) x := by
      obtain hn | hp := lt_or_gt_of_ne hx
      · simpa [Real.sign_of_neg hn] using (hasDerivAt_abs_neg hn).hasGradientAt
      · simpa [Real.sign_of_pos hp] using (hasDerivAt_abs_pos hp).hasGradientAt
    ext z
    rw [mem_innerProductSubdifferentialWithinAt_iff,
      subdifferentialWithinAt_eq_singleton (by simp) (by simpa only [Real.norm_eq_abs] using! (convexOn_norm (s:=(univ:Set ℝ)) convex_univ)) hd.hasFDerivAt]
    exact (toDualMap ℝ ℝ).injective.eq_iff
