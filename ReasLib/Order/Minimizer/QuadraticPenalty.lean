/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Order.Filter.Extr
import Mathlib.Tactic.Linarith

/-!
# Residual monotonicity for quadratic penalties

For each penalty parameter, choose a minimizer of the objective plus half the
parameter times the squared residual norm on a fixed feasible set. Comparing
the two minimizers at each pair of parameters shows that the residual norm is
nonincreasing as the parameter grows. This applies to the residual term in
Fletcher's smooth exact penalty subproblem.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*, Chapter 10.
-/

@[expose] public section

/-- A selection minimizing a real-valued objective plus half the parameter times the
squared residual norm has antitone residual norm on its set of parameters. -/
theorem IsMinOn.antitoneOn_quadraticPenalty_residual {X Y : Type*} [SeminormedAddCommGroup Y]
    (f : X → ℝ) (c : X → Y) (x : ℝ → X) {S : Set X} {T : Set ℝ}
    (hmem : ∀ σ ∈ T, x σ ∈ S)
    (hmin : ∀ σ ∈ T, IsMinOn (fun z => f z + (1 / 2 * σ) * ‖c z‖ ^ 2) S (x σ)) :
    AntitoneOn (fun σ => ‖c (x σ)‖) T := by
  intro a ha b hb hab
  obtain rfl | hab := hab.eq_or_lt
  · rfl
  have h₁ := (hmin a ha) (hmem b hb)
  have h₂ := (hmin b hb) (hmem a ha)
  change f (x a) + _ ≤ f (x b) + _ at h₁
  change f (x b) + _ ≤ f (x a) + _ at h₂
  by_contra! h
  have hsq : ‖c (x a)‖ ^ 2 < ‖c (x b)‖ ^ 2 := by
    nlinarith [norm_nonneg (c (x a)), norm_nonneg (c (x b))]
  nlinarith [mul_pos (sub_pos.mpr hab) (sub_pos.mpr hsq)]
