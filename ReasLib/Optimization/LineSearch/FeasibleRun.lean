/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import ReasLib.Optimization.LineSearch.FeasibleStep

/-!
# Feasible runs for constrained minimization

A feasible run starts at a feasible point in Euclidean space and uses a
positive step along a feasible gradient descent direction at each continuing
stage. The affine update preserves feasibility, and the next stage continues
exactly when the new iterate admits another feasible gradient descent direction.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 11.
-/

@[expose] public section

noncomputable section

namespace LineSearch

/-- A one-based feasible gradient descent run for an objective on a subset of Euclidean space.
The first iterate is the feasible initial point, and the first stage continues exactly when
that point admits a feasible gradient descent direction. At each continuing stage, the run uses
such a direction and a positive feasible step to form the next iterate by an affine update.
The next stage continues exactly when the current stage continues and the next iterate admits
a feasible gradient descent direction. -/
structure FeasibleRun (n : ℕ) where
  feasibleSet : Set (EuclideanSpace ℝ (Fin n))
  objective : EuclideanSpace ℝ (Fin n) → ℝ
  initialPoint : EuclideanSpace ℝ (Fin n)
  continues : ℕ → Prop
  iterate : ℕ → EuclideanSpace ℝ (Fin n)
  direction : ℕ → EuclideanSpace ℝ (Fin n)
  stepSize : ℕ → ℝ
  initialPoint_mem : initialPoint ∈ feasibleSet
  iterate_one : iterate 1 = initialPoint
  continues_one_iff :
    continues 1 ↔
      ∃ d : EuclideanSpace ℝ (Fin n),
        IsFeasibleGradientDescent objective initialPoint feasibleSet d
  feasible (k : ℕ) (hk : 1 ≤ k) (hcontinues : continues k) :
    iterate k ∈ feasibleSet
  direction_spec (k : ℕ) (hk : 1 ≤ k) (hcontinues : continues k) :
    IsFeasibleGradientDescent objective (iterate k) feasibleSet (direction k)
  step_search (k : ℕ) (hk : 1 ≤ k) (hcontinues : continues k) :
    stepSize k ∈ positiveFeasibleSteps (iterate k) (direction k) feasibleSet
  iterate_succ (k : ℕ) (hk : 1 ≤ k) (hcontinues : continues k) :
    iterate (k + 1) = iterate k + stepSize k • direction k
  continues_succ_iff (k : ℕ) (hk : 1 ≤ k) :
    continues (k + 1) ↔
      continues k ∧
        ∃ d : EuclideanSpace ℝ (Fin n),
          IsFeasibleGradientDescent objective (iterate (k + 1)) feasibleSet d

namespace FeasibleRun

variable {n : ℕ}

/-- The set of feasible points recorded by the method. -/
def feasiblePoints (method : FeasibleRun n) : Set (EuclideanSpace ℝ (Fin n)) :=
  method.feasibleSet

/-- Membership in `method.feasiblePoints` is equivalent to membership in the recorded feasible set. -/
theorem mem_feasibleSet_iff
    (method : FeasibleRun n) (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ method.feasiblePoints ↔ x ∈ method.feasibleSet :=
  Iff.rfl

/-- A run is terminated at stage `k` when its iterate admits no feasible gradient
descent direction. -/
def terminatedAt (method : FeasibleRun n) (k : ℕ) : Prop :=
  ¬ ∃ d : EuclideanSpace ℝ (Fin n),
      IsFeasibleGradientDescent
        method.objective (method.iterate k) method.feasibleSet d

/-- Termination at stage `k` is equivalent to the absence of a feasible gradient descent
direction at the iterate of that stage. -/
theorem terminatedAt_iff
    (method : FeasibleRun n) (k : ℕ) :
    method.terminatedAt k ↔
      ¬ ∃ d : EuclideanSpace ℝ (Fin n),
        IsFeasibleGradientDescent
          method.objective (method.iterate k) method.feasibleSet d :=
  Iff.rfl

/-- The initial point recorded by `method` lies in the feasible set of `method`. -/
theorem initialPoint_mem_feasibleSet
    (method : FeasibleRun n) :
    method.initialPoint ∈ method.feasibleSet :=
  method.initialPoint_mem

/-- The first iterate of `method` is the recorded initial point `x₁`. -/
theorem iterate_one_eq_initialPoint
    (method : FeasibleRun n) :
    method.iterate 1 = method.initialPoint :=
  method.iterate_one

/-- The initial iterate of `method` is the recorded feasible initial point. -/
theorem iterate_one_mem_feasibleSet
    (method : FeasibleRun n) :
    method.iterate 1 ∈ method.feasibleSet := by
  simpa [method.iterate_one_eq_initialPoint] using method.initialPoint_mem_feasibleSet

/-- The initial stage continues exactly when the first iterate admits a feasible gradient
descent direction. -/
theorem continues_one_iff_exists_feasibleDescentDirection
    (method : FeasibleRun n) :
    method.continues 1 ↔
      ∃ d : EuclideanSpace ℝ (Fin n),
        IsFeasibleGradientDescent
          method.objective (method.iterate 1) method.feasibleSet d := by
  simpa [method.iterate_one] using method.continues_one_iff

/-- At a continuing stage `k ≥ 1`, the recorded step size is positive. -/
theorem stepSize_pos
    (method : FeasibleRun n) (k : ℕ) (hk : 1 ≤ k)
    (hcontinues : method.continues k) :
    0 < method.stepSize k := by
  exact
    (mem_positiveFeasibleSteps_iff
      (method.iterate k) (method.direction k) method.feasibleSet (method.stepSize k)).1
      (method.step_search k hk hcontinues) |>.1

/-- After a continuing stage `k ≥ 1`, the affine step places the next iterate in the
feasible set. -/
theorem iterate_succ_mem_feasibleSet
    (method : FeasibleRun n) (k : ℕ) (hk : 1 ≤ k)
    (hcontinues : method.continues k) :
    method.iterate (k + 1) ∈ method.feasibleSet := by
  rw [method.iterate_succ k hk hcontinues]
  exact
    (mem_positiveFeasibleSteps_iff
      (method.iterate k) (method.direction k) method.feasibleSet (method.stepSize k)).1
      (method.step_search k hk hcontinues) |>.2

/-- After a continuing stage `k ≥ 1`, continuation at stage `k + 1` is equivalent
to failure of the termination test there. -/
theorem continues_succ_iff_not_terminatedAt
    (method : FeasibleRun n) (k : ℕ) (hk : 1 ≤ k)
    (hcontinues : method.continues k) :
    method.continues (k + 1) ↔ ¬ method.terminatedAt (k + 1) := by
  classical
  have hsucc' := method.continues_succ_iff k hk
  simpa [terminatedAt, hcontinues] using hsucc'

end FeasibleRun

end LineSearch
