/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.GradientDescent.Iteration
public import ReasLib.Optimization.LineSearch.Step

/-!
# Exact line-search gradient sequences

An exact sequence minimizes the objective along the nonnegative ray from each
iterate in the negative-gradient direction and takes the corresponding step.
Since zero is an admissible step size, every successor has objective value at
most that of its predecessor. Thus the objective values form an antitone sequence.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 3.
-/

@[expose] public section

namespace GradientDescent

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The line-search profile of `f` at `x` along the negative gradient, defined on all real
step sizes. -/
noncomputable def lineSearchProfile (f : E → ℝ) (x : E) : ℝ → ℝ :=
  LineSearch.profile f x (direction f x)

/-- At each index `k`, the step size `α k` minimizes the line-search profile along the negative
gradient over nonnegative step sizes, and `x (k + 1)` is the corresponding gradient descent
update of `x k`. -/
def IsExactSequence (f : E → ℝ) (x : ℕ → E) (α : ℕ → ℝ) : Prop :=
  ∀ k : ℕ,
    IsExactLineSearchStepOnNonnegativeRay f (x k) (direction f (x k)) (α k) ∧
      x (k + 1) = update f (α k) (x k)

/-- A trajectory is an exact gradient descent sequence precisely when every step minimizes
the profile over nonnegative step sizes and the successor is the corresponding affine update. -/
theorem isExactSequence_iff (f : E → ℝ) (x : ℕ → E) (α : ℕ → ℝ) :
    IsExactSequence f x α ↔
      ∀ k : ℕ,
        IsExactLineSearchStepOnNonnegativeRay f (x k) (direction f (x k)) (α k) ∧
          x (k + 1) = update f (α k) (x k) :=
  Iff.rfl

/-- At index `k` of an exact gradient descent sequence, `α k` is a nonnegative minimizer of
the profile along the negative gradient at `x k`. -/
theorem IsExactSequence.exactLineSearch
    {f : E → ℝ} {x : ℕ → E} {α : ℕ → ℝ}
    (hSeq : IsExactSequence f x α) (k : ℕ) :
    IsExactLineSearchStepOnNonnegativeRay f (x k) (direction f (x k)) (α k) :=
  (hSeq k).1

/-- The successor of `x k` in an exact gradient descent sequence is its affine update with
step size `α k`. -/
theorem IsExactSequence.update
    {f : E → ℝ} {x : ℕ → E} {α : ℕ → ℝ}
    (hSeq : IsExactSequence f x α) (k : ℕ) :
    x (k + 1) = GradientDescent.update f (α k) (x k) :=
  (hSeq k).2

/-- Each exact gradient descent step has objective value at most that of the current iterate. -/
theorem IsExactSequence.objective_succ_le
    {f : E → ℝ} {x : ℕ → E} {α : ℕ → ℝ}
    (hSeq : IsExactSequence f x α) (k : ℕ) :
    f (x (k + 1)) ≤ f (x k) := by
  -- The zero step is admissible on the same search ray.
  have hMin :=
    lineSearchObjective_le_zero_of_isExactLineSearchStepOnNonnegativeRay (hSeq.exactLineSearch k)
  rw [LineSearch.profile_zero] at hMin
  rw [hSeq.update k]
  simpa only [LineSearch.profile_apply, update_apply] using hMin

/-- The objective values along an exact gradient descent sequence form an antitone sequence. -/
theorem IsExactSequence.objective_antitone
    {f : E → ℝ} {x : ℕ → E} {α : ℕ → ℝ}
    (hSeq : IsExactSequence f x α) :
    Antitone (fun k : ℕ ↦ f (x k)) :=
  antitone_nat_of_succ_le hSeq.objective_succ_le

end GradientDescent
