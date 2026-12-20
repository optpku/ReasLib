/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Calculus.LeastSquares

/-!
# Gauss–Newton iteration with a stopping tolerance

An active Gauss–Newton iteration adds a step solving the normal equation
with Gram matrix `Jᵀ J` and right-hand side `-Jᵀ r`. The stopping test
compares the norm of `Jᵀ r` with a tolerance. Once the test holds, all later
iterates equal the current one, and the first index satisfying the test is
a terminal index.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Section 7.2.
-/

@[expose] public section

noncomputable section

open Matrix

namespace GaussNewton

variable {m n : ℕ}

/-- A Gauss–Newton iteration for residual map `r` and Jacobian map
`J` starts from `x₀`, uses a tolerance `ε`, stops whenever `‖J(xₖ)ᵀ r(xₖ)‖ ≤ ε`, and
otherwise chooses a step `sₖ` solving `J(xₖ)ᵀ J(xₖ) sₖ = -J(xₖ)ᵀ r(xₖ)` and updates
`xₖ₊₁ = xₖ + sₖ`; once the stopping test fires, the iterate sequence stays constant. -/
structure Iteration
    (J : EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x0 : EuclideanSpace ℝ (Fin n)) (ε : ℝ) where
  x : ℕ → EuclideanSpace ℝ (Fin n)
  step : ℕ → EuclideanSpace ℝ (Fin n)
  x_zero : x 0 = x0
  step_solves_normalEquation (k : ℕ) (hActive : ε < ‖leastSquaresGradientOfJacobian J r (x k)‖) :
    (((J (x k))ᵀ * J (x k)) : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin (step k) =
      -leastSquaresGradientOfJacobian J r (x k)
  next_eq_of_active (k : ℕ) (hActive : ε < ‖leastSquaresGradientOfJacobian J r (x k)‖) :
    x (k + 1) = x k + step k
  next_eq_of_terminated (k : ℕ) (hTerm : ‖leastSquaresGradientOfJacobian J r (x k)‖ ≤ ε) :
    x (k + 1) = x k

namespace Iteration

variable {J : EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin n) ℝ}
  {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
  {x0 : EuclideanSpace ℝ (Fin n)} {ε : ℝ}

/-- The sequence of iterates recorded by a Gauss–Newton trajectory. -/
def iterates (iter : Iteration J r x0 ε) : ℕ → EuclideanSpace ℝ (Fin n) :=
  iter.x

/-- The iterate at index `k` is the point recorded by the trajectory at that index. -/
theorem iterates_apply (iter : Iteration J r x0 ε) (k : ℕ) :
    iter.iterates k = iter.x k :=
  rfl

/-- The algorithm terminates at stage `k` when the Gauss-Newton gradient norm is at most `ε`. -/
def terminatedAt (iter : Iteration J r x0 ε) (k : ℕ) : Prop :=
  ‖leastSquaresGradientOfJacobian J r (iter.x k)‖ ≤ ε

/-- The algorithm is active at stage `k` when the Gauss–Newton gradient norm exceeds `ε`. -/
def activeAt (iter : Iteration J r x0 ε) (k : ℕ) : Prop :=
  ε < ‖leastSquaresGradientOfJacobian J r (iter.x k)‖

/-- Expanding `terminatedAt` gives the stopping inequality. -/
theorem terminatedAt_iff (iter : Iteration J r x0 ε) (k : ℕ) :
    terminatedAt iter k ↔ ‖leastSquaresGradientOfJacobian J r (iter.x k)‖ ≤ ε :=
  Iff.rfl

/-- Expanding `activeAt` gives the active-iteration inequality used in the update clauses. -/
theorem activeAt_iff (iter : Iteration J r x0 ε) (k : ℕ) :
    activeAt iter k ↔ ε < ‖leastSquaresGradientOfJacobian J r (iter.x k)‖ :=
  Iff.rfl

/-- The active and terminated predicates are complementary reformulations of the same stopping
test. -/
theorem activeAt_iff_not_terminatedAt
    (iter : Iteration J r x0 ε) (k : ℕ) :
    iter.activeAt k ↔ ¬ iter.terminatedAt k := by
  rw [activeAt_iff, terminatedAt_iff]
  constructor
  · exact not_le_of_gt
  · exact lt_of_not_ge

/-- Once the stopping test fires, the next iterate is unchanged. -/
theorem next_eq_of_terminatedAt
    (iter : Iteration J r x0 ε) (k : ℕ) (hTerm : iter.terminatedAt k) :
    iter.x (k + 1) = iter.x k :=
  iter.next_eq_of_terminated k hTerm

/-- Termination at stage `k` forces termination at stage `k + 1`. -/
theorem terminatedAt_succ
    (iter : Iteration J r x0 ε) {k : ℕ} (hTerm : iter.terminatedAt k) :
    iter.terminatedAt (k + 1) := by
  simpa [terminatedAt, iter.next_eq_of_terminated k hTerm] using hTerm

/-- After termination, the iterate sequence stays constant on the whole tail. -/
theorem eq_of_terminated_le
    (iter : Iteration J r x0 ε) {k t : ℕ}
    (hTerm : iter.terminatedAt k) (hkt : k ≤ t) :
    iter.x t = iter.x k := by
  induction hkt with
  | refl =>
      rfl
  | @step t _ ih =>
      have hTerm_t : iter.terminatedAt t := by
        rw [terminatedAt, ih]
        exact hTerm
      calc
        iter.x (t + 1) = iter.x t := iter.next_eq_of_terminated t hTerm_t
        _ = iter.x k := ih

/-- `iter.IsTerminalIndex k` means that the stopping test has fired at stage `k`, and the
iterate sequence stays constant afterwards. -/
def IsTerminalIndex (iter : Iteration J r x0 ε) (k : ℕ) : Prop :=
  iter.terminatedAt k ∧ ∀ t : ℕ, k ≤ t → iter.x t = iter.x k

/-- Unfolding `iter.IsTerminalIndex k` gives the stopping test together with the constant tail. -/
theorem isTerminalIndex_iff
    (iter : Iteration J r x0 ε) (k : ℕ) :
    iter.IsTerminalIndex k ↔ iter.terminatedAt k ∧ ∀ t : ℕ, k ≤ t → iter.x t = iter.x k :=
  Iff.rfl

/-- Any terminated stage is automatically a terminal index because the iteration stabilizes
after stopping. -/
theorem isTerminalIndex_of_terminated
    (iter : Iteration J r x0 ε) {k : ℕ} (hTerm : iter.terminatedAt k) :
    iter.IsTerminalIndex k := by
  exact ⟨hTerm, fun t hkt ↦ iter.eq_of_terminated_le hTerm hkt⟩

/-- At an active stage, the recorded step solves the Gauss–Newton normal equation and
adding that step gives the next iterate. -/
theorem stepSpec
    (iter : Iteration J r x0 ε) (k : ℕ) (hActive : iter.activeAt k) :
    (((J (iter.x k))ᵀ * J (iter.x k)) : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin (iter.step k) =
      -leastSquaresGradientOfJacobian J r (iter.x k) ∧
      iter.x (k + 1) = iter.x k + iter.step k := by
  exact ⟨iter.step_solves_normalEquation k hActive, iter.next_eq_of_active k hActive⟩

end Iteration

end GaussNewton
