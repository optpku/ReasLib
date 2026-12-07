/-
Copyright (c) 2026 Terence Tao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, Terence Tao, sendov
ReasBook module-path adaptation: Chengliang Tan.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Real exponential interval integrals

This file evaluates the oriented interval integral of a real exponential with nonzero slope.
-/

public section

namespace intervalIntegral

/-- For a nonzero real slope `c` and arbitrary real endpoints `a` and `b`,
`∫ₐᵇ exp(ct) dt = (exp(cb) - exp(ca)) / c`. -/
lemma integral_exp_mul {c : ℝ} (hc : c ≠ 0) (a b : ℝ) :
    (∫ t in a..b, Real.exp (c * t)) = (Real.exp (c * b) - Real.exp (c * a)) / c := by
  have h := integral_comp_mul_left (a := a) (b := b) (fun y : ℝ => Real.exp y) hc
  simpa only [integral_exp, smul_eq_mul, div_eq_inv_mul] using h

end intervalIntegral
