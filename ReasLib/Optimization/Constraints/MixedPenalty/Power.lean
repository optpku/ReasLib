module

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

public import ReasLib.Optimization.Constraints.MixedPenalty
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import ReasLib.Optimization.Problems.WeightedSum

/-!
# Power penalties for mixed constraints

A power penalty adds a weighted real power of the signed violation norm
to the objective. Positive weights and exponents give a penalty that
vanishes at zero violation and grows without bound with the violation norm.
Exponent two recovers the quadratic penalty.

As the positive weight grows, the attained penalty and original objective
values are nondecreasing along global minimizers, and the violation norm
is nonincreasing for a positive exponent. With nonnegative weight and
exponent, a global penalty minimizer also minimizes the original objective
over the points whose violation norm is at most its own.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Section 10.2.
-/

@[expose] public section

open Filter

namespace ReasLib.Optimization.Constraints

noncomputable section

variable {n m : ℕ}

/-- The objective with a signed constraint-violation penalty of real exponent `α`. -/
def MixedConstraintProblem.powerPenaltyObjective
    (problem : MixedConstraintProblem n m) (σ α : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  problem.objective x + σ * Real.rpow ‖problem.constraintViolation x‖ α

/-- At `x`, the power penalty objective adds `σ` times the `α`-power of the signed
constraint-violation norm to the original objective value. -/
@[simp] theorem MixedConstraintProblem.powerPenaltyObjective_apply
    (problem : MixedConstraintProblem n m) (σ α : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    problem.powerPenaltyObjective σ α x =
      problem.objective x + σ * Real.rpow ‖problem.constraintViolation x‖ α :=
  rfl

/-- For a nonnegative penalty parameter `σ` and nonnegative exponent `α`, a global
minimizer `xσ` of the power-penalized objective minimizes the original objective
among points whose constraint-violation norm is at most that attained at `xσ`. -/
theorem MixedConstraintProblem.objective_isMinOn_violationSublevel
    (problem : MixedConstraintProblem n m) {σ α : ℝ} (hσ : 0 ≤ σ) (hα : 0 ≤ α)
    (xσ : EuclideanSpace ℝ (Fin n))
    (hxσ : IsMinOn (problem.powerPenaltyObjective σ α) Set.univ xσ) :
    IsMinOn problem.objective
      ((fun x ↦ ‖problem.constraintViolation x‖) ⁻¹' Set.Iic ‖problem.constraintViolation xσ‖)
      xσ := by
  have hmax : IsMaxOn (fun x ↦ σ * Real.rpow ‖problem.constraintViolation x‖ α)
      ((fun x ↦ ‖problem.constraintViolation x‖) ⁻¹' Set.Iic ‖problem.constraintViolation xσ‖)
      xσ := by
    refine isMaxOn_iff.mpr ?_
    intro x hx
    have hviol : ‖problem.constraintViolation x‖ ≤ ‖problem.constraintViolation xσ‖ := hx
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hviol hα) hσ
  simpa only [problem.powerPenaltyObjective_apply, add_sub_cancel_right] using
    (hxσ.on_subset (Set.subset_univ _)).sub hmax

/-- For positive weight `σ`, the power penalty objective at exponent two equals the
objective function of the bundled Courant quadratic penalty. -/
theorem MixedConstraintProblem.powerPenaltyObjective_eq_quadratic
    (problem : MixedConstraintProblem n m) (σ : ℝ) (hσ : 0 < σ) :
    problem.powerPenaltyObjective σ (2 : ℝ) = (MixedPenalty.quadratic problem σ hσ).toFun := by
  funext x
  rw [MixedConstraintProblem.powerPenaltyObjective_apply, MixedPenalty.quadratic_apply,
    Real.rpow_eq_pow, Real.rpow_two]

namespace MixedPenalty

/-- A positive power of the norm vanishes at zero. -/
theorem power_term_zero {E : Type*} [SeminormedAddCommGroup E]
    (σ α : ℝ) (hα : 0 < α) :
    (fun c : E ↦ σ * Real.rpow ‖c‖ α) 0 = 0 := by
  simp [Real.zero_rpow hα.ne']

/-- A positive multiple of a positive power of the norm diverges along the cocompact filter. -/
theorem power_term_tendsto {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    (σ α : ℝ) (hσ : 0 < σ) (hα : 0 < α) :
    Tendsto (fun c : E ↦ σ * Real.rpow ‖c‖ α) (cocompact E) atTop := by
  have hnorm : Tendsto (fun c : E ↦ ‖c‖) (cocompact E) atTop := by
    simpa [dist_eq_norm] using tendsto_dist_right_cocompact_atTop (0 : E)
  have hpow : Tendsto (fun c : E ↦ ‖c‖ ^ α) (cocompact E) atTop :=
    (tendsto_rpow_atTop hα).comp hnorm
  simpa only [Real.rpow_eq_pow] using Tendsto.const_mul_atTop hσ hpow

/-- The penalty whose term is a positive multiple of a positive real power of the norm. -/
def power (problem : MixedConstraintProblem n m) (α : ℝ) (hα : 0 < α)
    (σ : ℝ) (hσ : 0 < σ) : MixedPenalty problem where
  penaltyTerm := fun c ↦ σ * Real.rpow ‖c‖ α
  penaltyTerm_zero := power_term_zero σ α hα
  penaltyTerm_tendsto_atTop := power_term_tendsto σ α hσ hα

/-- Evaluating the bundled penalty with positive weight and exponent gives the power penalty
objective at the same point. -/
@[simp] theorem power_apply
    (problem : MixedConstraintProblem n m) (α : ℝ) (hα : 0 < α)
    (σ : ℝ) (hσ : 0 < σ) (x : EuclideanSpace ℝ (Fin n)) :
    (power problem α hα σ hσ).toFun x = problem.powerPenaltyObjective σ α x :=
  rfl

end MixedPenalty

/-- For positive weight and exponent, the power penalty objective equals the objective
function of the bundled power penalty. -/
theorem MixedConstraintProblem.powerPenaltyObjective_eq_power
    (problem : MixedConstraintProblem n m) (α : ℝ) (hα : 0 < α)
    (σ : ℝ) (hσ : 0 < σ) :
    problem.powerPenaltyObjective σ α = (MixedPenalty.power problem α hα σ hσ).toFun :=
  rfl

namespace MixedConstraintProblem

/-- If `x σ` globally minimizes the power penalty objective for each positive weight `σ`
and a fixed real exponent `α`, then the attained penalty objective value at `σ₁` is at most
the attained value at `σ₂` whenever `0 < σ₁ < σ₂`. -/
theorem powerPenaltyValue_le
    (problem : MixedConstraintProblem n m) {α : ℝ} (x : ℝ → EuclideanSpace ℝ (Fin n))
    (hx : ∀ {σ : ℝ}, 0 < σ → IsMinOn (problem.powerPenaltyObjective σ α) Set.univ (x σ))
    {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₁₂ : σ₁ < σ₂) :
    problem.powerPenaltyObjective σ₁ α (x σ₁) ≤ problem.powerPenaltyObjective σ₂ α (x σ₂) := by
  have hmin₁₂ : problem.powerPenaltyObjective σ₁ α (x σ₁) ≤
      problem.powerPenaltyObjective σ₁ α (x σ₂) :=
    (isMinOn_iff.mp (hx hσ₁)) (x σ₂) (Set.mem_univ _)
  have hnonneg : 0 ≤ Real.rpow ‖problem.constraintViolation (x σ₂)‖ α :=
    Real.rpow_nonneg (norm_nonneg _) _
  calc
    problem.powerPenaltyObjective σ₁ α (x σ₁) ≤
        problem.powerPenaltyObjective σ₁ α (x σ₂) := hmin₁₂
    _ ≤ problem.powerPenaltyObjective σ₂ α (x σ₂) := by
      rw [problem.powerPenaltyObjective_apply, problem.powerPenaltyObjective_apply]
      exact add_le_add_right (mul_le_mul_of_nonneg_right hσ₁₂.le hnonneg) _

/-- If `x σ` globally minimizes the power penalty objective for each positive weight `σ`
and a fixed real exponent `α`, then the `α`-power of the signed constraint-violation norm
at `x σ₂` is at most that at `x σ₁` whenever `0 < σ₁ < σ₂`. -/
theorem violationRpow_le_of_powerPenalty_isMinOn
    (problem : MixedConstraintProblem n m) {α : ℝ} (x : ℝ → EuclideanSpace ℝ (Fin n))
    (hx : ∀ {σ : ℝ}, 0 < σ → IsMinOn (problem.powerPenaltyObjective σ α) Set.univ (x σ))
    {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₁₂ : σ₁ < σ₂) :
    Real.rpow ‖problem.constraintViolation (x σ₂)‖ α ≤
      Real.rpow ‖problem.constraintViolation (x σ₁)‖ α :=
  (weightedSum_minimizer_tradeoff problem.objective
    (fun a ↦ Real.rpow ‖problem.constraintViolation a‖ α)
    Set.univ (t₁ := σ₁) (t₂ := σ₂) (Set.mem_univ (x σ₁)) (Set.mem_univ (x σ₂))
    (by simpa only [isMinOn_iff, powerPenaltyObjective_apply] using hx hσ₁)
    (by simpa only [isMinOn_iff, powerPenaltyObjective_apply] using hx (lt_trans hσ₁ hσ₁₂))
    hσ₁.le hσ₁₂).2

/-- If `x σ` globally minimizes the power penalty objective for each positive weight `σ`
and a fixed real exponent `α`, then the original objective value at `x σ₁` is at most
that at `x σ₂` whenever `0 < σ₁ < σ₂`. -/
theorem objective_le_of_powerPenalty_isMinOn
    (problem : MixedConstraintProblem n m) {α : ℝ} (x : ℝ → EuclideanSpace ℝ (Fin n))
    (hx : ∀ {σ : ℝ}, 0 < σ → IsMinOn (problem.powerPenaltyObjective σ α) Set.univ (x σ))
    {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₁₂ : σ₁ < σ₂) :
    problem.objective (x σ₁) ≤ problem.objective (x σ₂) :=
  (weightedSum_minimizer_tradeoff problem.objective
    (fun a ↦ Real.rpow ‖problem.constraintViolation a‖ α)
    Set.univ (t₁ := σ₁) (t₂ := σ₂) (Set.mem_univ (x σ₁)) (Set.mem_univ (x σ₂))
    (by simpa only [isMinOn_iff, powerPenaltyObjective_apply] using hx hσ₁)
    (by simpa only [isMinOn_iff, powerPenaltyObjective_apply] using hx (lt_trans hσ₁ hσ₁₂))
    hσ₁.le hσ₁₂).1

/-- If `x σ` globally minimizes the power penalty objective for each positive weight `σ`
and a fixed positive exponent `α`, then the signed constraint-violation norm at `x σ₂`
is at most that at `x σ₁` whenever `0 < σ₁ < σ₂`. -/
theorem violationNorm_le_of_powerPenalty_isMinOn
    (problem : MixedConstraintProblem n m) {α : ℝ} (x : ℝ → EuclideanSpace ℝ (Fin n))
    (hx : ∀ {σ : ℝ}, 0 < σ → IsMinOn (problem.powerPenaltyObjective σ α) Set.univ (x σ))
    (hα : 0 < α) {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₁₂ : σ₁ < σ₂) :
    ‖problem.constraintViolation (x σ₂)‖ ≤ ‖problem.constraintViolation (x σ₁)‖ :=
  (Real.rpow_le_rpow_iff (norm_nonneg _) (norm_nonneg _) hα).mp
    (problem.violationRpow_le_of_powerPenalty_isMinOn x hx hσ₁ hσ₁₂)

end MixedConstraintProblem

end

end ReasLib.Optimization.Constraints
