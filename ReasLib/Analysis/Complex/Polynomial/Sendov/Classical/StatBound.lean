/-
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 Terence Tao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, Terence Tao, sendov
ReasBook module-path adaptation: Chengliang Tan.
-/

module

public import ReasLib.Analysis.Complex.Polynomial.Sendov.Classical.FiniteDegreeBound
public import ReasLib.Analysis.Complex.Polynomial.Sendov.Classical.LargeDegreeConclusion
import Lean.Elab.Tactic.Omega

/-!
# The classical Sendov numerical bound

The finite-degree certificates through degree 100 and the analytic bound from degree 101
give a strict upper bound on `R n α` throughout the feasible parameter range for `n ≥ 5`.
-/

public section

namespace Sendov.Classical

variable {α : ℝ}

/-- The classical Sendov bound `R n α` is strictly less than `1` for every degree `n ≥ 5`
and every real `α` with `0 ≤ α ≤ 17` satisfying the feasibility condition `c n α ^ 2 ≤ A n α`. -/
theorem stat_lt_one {n : ℕ} (hn : 5 ≤ n) (hα : 0 ≤ α) (hα' : α ≤ 17)
    (hfeas : c n α ^ 2 ≤ A n α) : R n α < 1 := by
  rcases Nat.lt_or_ge n 101 with h | h
  · exact finite_range_le_100 hn (by omega) hα hα' hfeas
  · exact large_degree h hα hα' hfeas

/-- For `n ≥ 5` and real `α` with `0 ≤ α ≤ 17`, the feasibility condition `c n α ^ 2 ≤ A n α`
is incompatible with `1 ≤ R n α`. -/
theorem stat_contradiction {n : ℕ} (hn : 5 ≤ n) (hα : 0 ≤ α) (hα' : α ≤ 17)
    (hfeas : c n α ^ 2 ≤ A n α) (hstat : 1 ≤ R n α) : False :=
  absurd hstat (not_le.2 (stat_lt_one hn hα hα' hfeas))

end Sendov.Classical
