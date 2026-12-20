/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.LevelMethod.IterationBound
public import Mathlib.Topology.MetricSpace.Bounded

/-!
# Diameter-based stopping bound for the level method

On a bounded feasible set of diameter `D`, suppose lower estimates are valid
and intervals over which the positive gap stays above a prescribed fraction
of its initial value obey the assumed length bound. The level method then has
a stopping index by `⌊M_f² D² / (ε² α (1 - α)² (2 - α))⌋ + 1`. At any stopping
index, the best recorded value is within the tolerance `ε` of the optimum.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization* (2004), Chapter 3.
-/

public section

open scoped LevelMethodNotation

namespace LevelMethodHistory

/-- Let `Q` be a bounded feasible set with diameter `D`. Suppose the history's lower estimates
are at most `fStar` and, on each interval whose positive terminal gap `δ_p` is at least
`(1 - α) δ_k`, its length is at most `M_f^2 D^2 / ((1 - α)^2 δ_p^2)`. For a positive
tolerance `ε` and `0 < α < 1`, the level method stops by iteration
`⌊M_f^2 D^2 / (ε^2 α (1 - α)^2 (2 - α))⌋ + 1`. At every stopping index `k`,
the error `history.optimalValue k - fStar` is at most `ε`. -/
theorem exists_stop_le_iterationCap_and_sub_optimum_le_of_diam {X : Type u} [PseudoMetricSpace X]
    {Q : Set X} (hQ_bounded : Bornology.IsBounded Q)
    {history : LevelMethodHistory} {fStar : ℝ}
    {M_f : NNReal} {ε : Set.Ioi (0 : ℝ)} {α : Set.Ioo (0 : ℝ) 1}
    (hvalidLower : ∀ k : ℕ, history.approximateOptimalValue k ≤ fStar)
    (hblock :
      ∀ {k p : ℕ}, k ≤ p →
        δ[history](p) ≥ (1 - α) * δ[history](k) →
        0 < δ[history](p) →
        ((p + 1 - k : ℕ) : ℝ) ≤
          (M_f ^ (2 : ℕ) * (Metric.diam Q) ^ (2 : ℕ)) /
            ((1 - α) ^ (2 : ℕ) * δ[history](p) ^ (2 : ℕ))) :
    (∃ k ≤ levelMethodIterationCap M_f (Metric.diam Q) ε α,
      history.shouldStop ε k) ∧
      ∀ k : ℕ,
        history.shouldStop ε k →
          history.optimalValue k - fStar ≤ ε := by
  have _ : Metric.ediam Q ≠ ⊤ := hQ_bounded.ediam_ne_top
  exact exists_stop_le_iterationCap_and_sub_optimum_le
    history (D := Metric.diam Q) ε.2 α.2 hvalidLower hblock

end LevelMethodHistory
