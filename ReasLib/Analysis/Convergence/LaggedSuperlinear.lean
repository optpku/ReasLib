/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Normed.Group.Defs
public import Mathlib.Order.Filter.AtTopBot.Basic
public import ReasLib.Analysis.Convergence.SuperlinearErrorBound

/-!
# Local lagged superlinear convergence

For every starting point within a common radius, the trajectory must start
at that point and converge to the target. Eventually the next norm error
is bounded by a common positive constant times the product of the current
error and the error a fixed number of steps earlier. The starting index
for the estimate may depend on the trajectory and must be at least the lag.
-/

@[expose] public section

universe u

variable {E : Type u} [SeminormedAddCommGroup E]

/-- A trajectory family has local lagged superlinear convergence to `xStar` if there are a
positive radius `ε` and a positive coefficient `c` such that each initial point `x0` with
`‖x0 - xStar‖ < ε` generates a trajectory starting at `x0` and converging to `xStar`.
For each such trajectory, the norm errors `r k = ‖trajectory x0 k - xStar‖` satisfy
`r (k + 1) ≤ c * r k * r (k - lag)` from some index `N ≥ lag` onward. -/
def HasLocalLaggedSuperlinearConvergence
    (trajectory : E → ℕ → E)
    (xStar : E) (lag : ℕ) : Prop :=
  ∃ ε > 0, ∃ c > 0,
    ∀ ⦃x0 : E⦄, ‖x0 - xStar‖ < ε →
      trajectory x0 0 = x0 ∧
        Filter.Tendsto (trajectory x0) Filter.atTop (nhds xStar) ∧
        ∃ N,
          HasEventuallySuperlinearErrorBound
            (fun k ↦ ‖trajectory x0 k - xStar‖)
            lag c N

/-- Local lagged superlinear convergence is equivalent to initialization and convergence for
every starting point strictly within a common positive radius, together with a pointwise
lagged error estimate using a common positive coefficient and a cutoff that may depend on
the starting point. -/
theorem hasLocalLaggedSuperlinearConvergence_iff
    (trajectory : E → ℕ → E) (xStar : E) (lag : ℕ) :
    HasLocalLaggedSuperlinearConvergence trajectory xStar lag ↔
      ∃ ε > 0, ∃ c > 0,
        ∀ ⦃x0 : E⦄, ‖x0 - xStar‖ < ε →
          trajectory x0 0 = x0 ∧
            Filter.Tendsto (trajectory x0) Filter.atTop (nhds xStar) ∧
            ∃ N, lag ≤ N ∧
              ∀ ⦃k : ℕ⦄, N ≤ k →
                ‖trajectory x0 (k + 1) - xStar‖ ≤
                  c * ‖trajectory x0 k - xStar‖ * ‖trajectory x0 (k - lag) - xStar‖ :=
  Iff.rfl
