/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Normed.Average
public import ReasLib.Optimization.Constraints.FeasibleSet
public import ReasLib.Analysis.Real.Sqrt
public import Mathlib.Data.EReal.Basic
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Tactic.Linarith

/-!
# Iteration bound for feasible partial averages

Suppose the weighted average over the latter half of the iterate history is
feasible and has objective gap at most `M / √(k + 1)`. For `M ≥ 0` and
`ε > 0`, the bound `k ≥ M² / ε² - 1` puts that average in the feasible
sublevel set at height `fOpt + ε`.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 8.
-/

@[expose] public section

universe u v

variable {E : Type u} {G : Type v}
variable [AddCommMonoid E] [Module ℝ E] [Norm G]
variable {m : ℕ}

/-- A feasible half-history averaged iterate whose objective gap is at most
`M / √(k + 1)` belongs to the feasible `(fOpt + ε)`-sublevel set whenever
`M ≥ 0`, `ε > 0`, and `M² / ε² - 1 ≤ k`. -/
theorem partial_averaging_iterate_mem_feasible_sublevel_set_of_iteration_count
    (x : ℕ → E) (γ : ℕ → ℝ) (h : ℕ → G)
    {X : Set E} {f : E → ℝ} {g : Fin m → E → ℝ}
    (fOpt M ε : ℝ) (k : ℕ)
    (hM : 0 ≤ M) (hε : 0 < ε)
    (h_rate : f (partial_averaging_sequence x γ h k) - fOpt ≤
      M / Real.sqrt ((k : ℝ) + 1))
    (h_feasible : partial_averaging_sequence x γ h k ∈
      dual_projected_subgradient_feasible_set X g)
    (hk : M ^ (2 : ℕ) / ε ^ (2 : ℕ) - 1 ≤ (k : ℝ)) :
    partial_averaging_sequence x γ h k ∈
      dual_projected_subgradient_feasible_set X g ∩
        (fun y ↦ (f y : EReal)) ⁻¹' Set.Iic (fOpt + ε : EReal) := by
  constructor
  · exact h_feasible
  · have h_rate_to_epsilon : M / Real.sqrt ((k : ℝ) + 1) ≤ ε :=
      rate_bound_of_iteration_count_lb M ε k hM hε hk
    have h_gap : f (partial_averaging_sequence x γ h k) - fOpt ≤ ε :=
      le_trans h_rate h_rate_to_epsilon
    have h_sublevel : f (partial_averaging_sequence x γ h k) ≤ fOpt + ε := by
      linarith
    change ((f (partial_averaging_sequence x γ h k) : EReal) ≤ (fOpt + ε : EReal))
    exact_mod_cast h_sublevel
