/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Xuran Sun, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Ring

/-!
# Second derivative of a real power of a function

For a real function `P` that is differentiable and nonzero near zero,
with derivative differentiable at zero, the second derivative of
`t ↦ (P t) ^ a` at zero has two terms. One is proportional to the
square of the first derivative of `P` and the other to its second
derivative, with coefficients given by the real power rule.
-/

open scoped Topology

namespace Real

/-- Second derivative of `t ↦ (P t)^a` at `0` under a local nonzero hypothesis. -/
public lemma deriv_deriv_rpow_const_comp_zero {P : ℝ → ℝ} {a : ℝ}
    (hP0 : P 0 ≠ 0)
    (hP_diff : ∀ᶠ t in 𝓝 0, DifferentiableAt ℝ P t)
    (hP_near : ∀ᶠ t in 𝓝 0, P t ≠ 0)
    (hP0_diff : DifferentiableAt ℝ P 0)
    (hP' : DifferentiableAt ℝ (deriv P) 0) :
    deriv (deriv (fun t => (P t) ^ a)) 0 =
      a * (a - 1) * (P 0) ^ (a - 1 - 1) * (deriv P 0) ^ 2 +
        a * (P 0) ^ (a - 1) * deriv (deriv P) 0 := by
  have heq : deriv (fun t => (P t) ^ a) =ᶠ[𝓝 0]
      fun t => a * (deriv P t * (P t) ^ (a - 1)) := by
    filter_upwards [hP_diff, hP_near] with t hd hn
    rw [_root_.deriv_rpow_const hd (Or.inl hn)]
    ring
  have hpow : DifferentiableAt ℝ (fun t => (P t) ^ (a - 1)) 0 :=
    hP0_diff.rpow_const (Or.inl hP0)
  rw [heq.deriv_eq, deriv_const_mul_field, deriv_fun_mul hP' hpow,
    _root_.deriv_rpow_const hP0_diff (Or.inl hP0)]
  ring

end Real
