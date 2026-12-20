/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Constraints.MixedConstraint
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Order.Filter.AtTopBot.Field

/-!
# Penalty functions for mixed constraints

A mixed penalty adds to the objective a function of the signed violation
vector that vanishes at zero and tends to infinity as the violation norm
grows. The penalty objective agrees with the original objective on feasible
points. A positive multiple of the squared violation norm gives the
quadratic penalty.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Section 10.1.
-/

@[expose] public section

open Filter

noncomputable section

namespace ReasLib.Optimization.Constraints

variable {n m : ℕ}

/-- A penalty function for `problem` is obtained from a penalty
term `h : ℝ^m → ℝ` with `h 0 = 0` and `h c → +∞` as `c` tends to infinity, and is evaluated
by `x ↦ f(x) + h (problem.constraintViolation x)` using the signed constraint-violation vector. -/
structure MixedPenalty (problem : MixedConstraintProblem n m) where
  penaltyTerm : EuclideanSpace ℝ (Fin m) → ℝ
  penaltyTerm_zero : penaltyTerm 0 = 0
  penaltyTerm_tendsto_atTop :
    Tendsto penaltyTerm (cocompact (EuclideanSpace ℝ (Fin m))) atTop

namespace MixedPenalty

/-- The coordinate exponential cannot be the penalty term of a one-constraint problem:
its value at the zero vector is one, whereas a penalty term must vanish there. -/
theorem not_exists_penaltyTerm_eq_exp (problem : MixedConstraintProblem n 1) :
    ¬ ∃ P : MixedPenalty problem,
      P.penaltyTerm = (fun c : EuclideanSpace ℝ (Fin 1) ↦ Real.exp (c 0)) := by
  rintro ⟨P, hP⟩
  have hzero := P.penaltyTerm_zero
  rw [hP] at hzero
  exact one_ne_zero (by simpa only [PiLp.zero_apply, Real.exp_zero] using hzero)

variable {problem : MixedConstraintProblem n m}

/-- Evaluating a penalty function adds the objective value to the penalty term applied to the
constraint-violation vector. -/
def toFun (P : MixedPenalty problem) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  problem.objective x + P.penaltyTerm (problem.constraintViolation x)

/-- Evaluating `P` at `x` expands to the formula `f(x) + h (problem.constraintViolation x)`. -/
theorem toFun_apply (P : MixedPenalty problem) (x : EuclideanSpace ℝ (Fin n)) :
    P.toFun x = problem.objective x + P.penaltyTerm (problem.constraintViolation x) :=
  rfl

/-- On feasible points, a penalty function agrees with the original objective. -/
theorem eq_objective_of_mem_feasibleSet
    (P : MixedPenalty problem) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ problem.feasibleSet) :
    P.toFun x = problem.objective x := by
  -- At a feasible point, the term is evaluated at the zero violation vector.
  rw [P.toFun_apply, (problem.mem_iff_constraintViolation_eq_zero x).1 hx, P.penaltyTerm_zero, add_zero]

/-- The quadratic penalty term `c ↦ σ * ‖c‖²` vanishes at `0`. -/
theorem quadraticPenaltyTerm_zero (σ : ℝ) :
    (fun c : EuclideanSpace ℝ (Fin m) ↦ σ * ‖c‖ ^ (2 : ℕ)) 0 = 0 := by
  simp

/-- For a positive penalty parameter `σ`, the quadratic penalty term tends to `+∞` along the
cocompact filter on `ℝ^m`. -/
theorem quadraticPenaltyTerm_tendsto_atTop (σ : ℝ) (hσ : 0 < σ) :
    Tendsto (fun c : EuclideanSpace ℝ (Fin m) ↦ σ * ‖c‖ ^ (2 : ℕ))
      (cocompact (EuclideanSpace ℝ (Fin m))) atTop := by
  -- Cocompact norm growth passes to the square and then to multiplication by a positive constant.
  have hnorm :
      Tendsto (fun c : EuclideanSpace ℝ (Fin m) ↦ ‖c‖)
        (cocompact (EuclideanSpace ℝ (Fin m))) atTop := by
    simpa [dist_eq_norm] using
      (tendsto_dist_right_cocompact_atTop (0 : EuclideanSpace ℝ (Fin m)))
  have hpow :
      Tendsto (fun c : EuclideanSpace ℝ (Fin m) ↦ ‖c‖ ^ (2 : ℕ))
        (cocompact (EuclideanSpace ℝ (Fin m))) atTop := by
    exact (tendsto_pow_atTop (show (2 : ℕ) ≠ 0 by decide)).comp hnorm
  exact Tendsto.const_mul_atTop hσ hpow

/-- The Courant quadratic penalty function with positive penalty parameter `σ`. -/
def quadratic (problem : MixedConstraintProblem n m) (σ : ℝ) (hσ : 0 < σ) :
    MixedPenalty problem where
  penaltyTerm := fun c ↦ σ * ‖c‖ ^ (2 : ℕ)
  penaltyTerm_zero := quadraticPenaltyTerm_zero σ
  penaltyTerm_tendsto_atTop := quadraticPenaltyTerm_tendsto_atTop σ hσ

/-- Evaluating the quadratic penalty function expands to
`f(x) + σ * ‖problem.constraintViolation x‖²`. -/
theorem quadratic_apply
    (problem : MixedConstraintProblem n m) (σ : ℝ) (hσ : 0 < σ) (x : EuclideanSpace ℝ (Fin n)) :
    (quadratic problem σ hσ).toFun x =
      problem.objective x + σ * ‖problem.constraintViolation x‖ ^ (2 : ℕ) :=
  rfl

end MixedPenalty

end ReasLib.Optimization.Constraints
