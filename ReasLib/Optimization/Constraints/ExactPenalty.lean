/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Order.Filter.Extr
public import Mathlib.Topology.Order.LocalExtr
public import ReasLib.Analysis.Convex.StrongDistance
public import ReasLib.Optimization.Constraints.MixedPenalty
public import ReasLib.Optimization.Problems.WeightedSum

/-!
# Nonsmooth exact penalties for mixed constraints

The penalty objective adds a weighted strong distance function of the signed
constraint violation to the original objective. A local penalty minimizer with
zero violation locally minimizes the original objective on the feasible set.
At global penalty minimizers, raising the positive weight can only increase
the original objective value and decrease the kernel value in the weak sense.
Each global minimizer at a nonnegative weight also minimizes the original
objective over its attained violation sublevel set.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Section 10.6.
-/

@[expose] public section

noncomputable section

namespace ReasLib.Optimization.Constraints

variable {n m : ℕ}

namespace MixedConstraintProblem

/-- The nonsmooth exact penalty objective adds `σ` times the kernel `h` of the signed
constraint-violation vector to the original objective. -/
def nonsmoothExactPenalty
    (problem : MixedConstraintProblem n m) (h : EuclideanSpace ℝ (Fin m) → ℝ) (σ : ℝ) :
    EuclideanSpace ℝ (Fin n) → ℝ :=
  fun x ↦ problem.objective x + σ * h (problem.constraintViolation x)

/-- At `x`, the nonsmooth exact penalty objective equals the original objective plus the
weighted kernel evaluated at the signed constraint violation. -/
@[simp] theorem nonsmoothExactPenalty_apply
    (problem : MixedConstraintProblem n m) (h : EuclideanSpace ℝ (Fin m) → ℝ)
    (σ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    problem.nonsmoothExactPenalty h σ x =
      problem.objective x + σ * h (problem.constraintViolation x) :=
  rfl

/-- If a strong distance kernel vanishes on the signed constraint-violation vector at `x`,
that vector is zero. -/
theorem violation_eq_zero_of_kernel_eq_zero
    (problem : MixedConstraintProblem n m) (h : EuclideanSpace ℝ (Fin m) → ℝ)
    [IsStrongDistanceFunction h] {x : EuclideanSpace ℝ (Fin n)}
    (hx : h (problem.constraintViolation x) = 0) : problem.constraintViolation x = 0 :=
  (IsStrongDistanceFunction.apply_eq_zero_iff h).mp hx

/-- A point is feasible if a strong distance kernel vanishes on its signed
constraint-violation vector. -/
theorem mem_feasibleSet_of_kernel_eq_zero
    (problem : MixedConstraintProblem n m) (h : EuclideanSpace ℝ (Fin m) → ℝ)
    [IsStrongDistanceFunction h] {x : EuclideanSpace ℝ (Fin n)}
    (hx : h (problem.constraintViolation x) = 0) : x ∈ problem.feasibleSet :=
  (problem.mem_iff_constraintViolation_eq_zero x).mpr
    (problem.violation_eq_zero_of_kernel_eq_zero h hx)

/-- For any real weight `σ`, the nonsmooth exact penalty objective with a strong distance
kernel agrees with the original objective at each feasible point. -/
theorem exactPenalty_eq_objective_of_mem
    (problem : MixedConstraintProblem n m) (h : EuclideanSpace ℝ (Fin m) → ℝ)
    [IsStrongDistanceFunction h] (σ : ℝ) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ problem.feasibleSet) :
    problem.nonsmoothExactPenalty h σ x = problem.objective x := by
  rw [problem.nonsmoothExactPenalty_apply, (problem.mem_iff_constraintViolation_eq_zero x).mp hx,
    IsStrongDistanceFunction.apply_zero h, mul_zero, add_zero]

/-- A local minimizer on the whole decision space of the nonsmooth exact penalty objective
at any real weight also locally minimizes the original objective on the feasible set if the
strong distance kernel vanishes on its signed constraint-violation vector. -/
theorem isLocalMinOn_objective_of_exactPenalty
    (problem : MixedConstraintProblem n m) (h : EuclideanSpace ℝ (Fin m) → ℝ)
    [IsStrongDistanceFunction h] {σ : ℝ} {xBar : EuclideanSpace ℝ (Fin n)}
    (h_zero : h (problem.constraintViolation xBar) = 0)
    (h_localMin : IsLocalMinOn (problem.nonsmoothExactPenalty h σ) Set.univ xBar) :
    IsLocalMinOn problem.objective problem.feasibleSet xBar := by
  have hxBar := problem.mem_feasibleSet_of_kernel_eq_zero h h_zero
  have h_localMin_feasible :=
    h_localMin.on_subset (Set.subset_univ problem.feasibleSet)
  refine h_localMin_feasible.congr ?_ hxBar
  exact Filter.mem_of_superset self_mem_nhdsWithin fun x hx ↦
    problem.exactPenalty_eq_objective_of_mem h σ hx

/-- If `x σ` globally minimizes the nonsmooth exact penalty objective with kernel `h`
for every positive weight `σ`, then the original objective value at `x σ₁` is at most
its value at `x σ₂` whenever `0 < σ₁ < σ₂`. -/
theorem objective_le_of_nonsmoothExactPenalty_isMinOn
    (problem : MixedConstraintProblem n m) (h : EuclideanSpace ℝ (Fin m) → ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin n))
    (hx : ∀ {σ : ℝ}, 0 < σ → IsMinOn (problem.nonsmoothExactPenalty h σ) Set.univ (x σ))
    {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₁₂ : σ₁ < σ₂) :
    problem.objective (x σ₁) ≤ problem.objective (x σ₂) :=
  (weightedSum_minimizer_tradeoff problem.objective (fun a ↦ h (problem.constraintViolation a))
    Set.univ (t₁ := σ₁) (t₂ := σ₂) (Set.mem_univ (x σ₁)) (Set.mem_univ (x σ₂))
    (by simpa only [isMinOn_iff, nonsmoothExactPenalty_apply] using hx hσ₁)
    (by simpa only [isMinOn_iff, nonsmoothExactPenalty_apply] using hx (lt_trans hσ₁ hσ₁₂))
    hσ₁.le hσ₁₂).1

/-- If `x σ` globally minimizes the nonsmooth exact penalty objective with kernel `h`
for every positive weight `σ`, then the kernel of the signed constraint violation at
`x σ₂` is at most its value at `x σ₁` whenever `0 < σ₁ < σ₂`. -/
theorem kernel_le_of_nonsmoothExactPenalty_isMinOn
    (problem : MixedConstraintProblem n m) (h : EuclideanSpace ℝ (Fin m) → ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin n))
    (hx : ∀ {σ : ℝ}, 0 < σ → IsMinOn (problem.nonsmoothExactPenalty h σ) Set.univ (x σ))
    {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₁₂ : σ₁ < σ₂) :
    h (problem.constraintViolation (x σ₂)) ≤ h (problem.constraintViolation (x σ₁)) :=
  (weightedSum_minimizer_tradeoff problem.objective (fun a ↦ h (problem.constraintViolation a))
    Set.univ (t₁ := σ₁) (t₂ := σ₂) (Set.mem_univ (x σ₁)) (Set.mem_univ (x σ₂))
    (by simpa only [isMinOn_iff, nonsmoothExactPenalty_apply] using hx hσ₁)
    (by simpa only [isMinOn_iff, nonsmoothExactPenalty_apply] using hx (lt_trans hσ₁ hσ₁₂))
    hσ₁.le hσ₁₂).2

/-- The exact-penalty violation sublevel set consists of points at which the kernel of the
signed constraint violation is at most `η`. -/
def nonsmoothExactPenaltySublevelSet
    (problem : MixedConstraintProblem n m) (h : EuclideanSpace ℝ (Fin m) → ℝ) (η : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | h (problem.constraintViolation x) ≤ η}

/-- Membership in the violation sublevel set is equivalent to the kernel value of the signed
constraint violation being at most `η`. -/
@[simp] theorem mem_nonsmoothExactPenaltySublevelSet
    (problem : MixedConstraintProblem n m) (h : EuclideanSpace ℝ (Fin m) → ℝ)
    (η : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ problem.nonsmoothExactPenaltySublevelSet h η ↔ h (problem.constraintViolation x) ≤ η :=
  Iff.rfl

/-- A global minimizer of the nonsmooth exact penalty objective with kernel `h` and
nonnegative weight `σ` minimizes the original objective on the sublevel set of
`h` applied to the signed constraint violation, at the threshold attained by the minimizer. -/
theorem isMinOn_objective_of_isMinOn_nonsmoothExactPenalty
    (problem : MixedConstraintProblem n m) (h : EuclideanSpace ℝ (Fin m) → ℝ)
    {σ : ℝ} (hσ : 0 ≤ σ) (xσ : EuclideanSpace ℝ (Fin n))
    (hxσ : IsMinOn (problem.nonsmoothExactPenalty h σ) Set.univ xσ) :
    IsMinOn problem.objective
      (problem.nonsmoothExactPenaltySublevelSet h (h (problem.constraintViolation xσ))) xσ := by
  let penalty : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ σ * h (problem.constraintViolation x)
  let s := problem.nonsmoothExactPenaltySublevelSet h (h (problem.constraintViolation xσ))
  have hpenalty : IsMaxOn penalty s xσ := by
    refine isMaxOn_iff.mpr ?_
    intro x hx
    have hle : h (problem.constraintViolation x) ≤ h (problem.constraintViolation xσ) :=
      (problem.mem_nonsmoothExactPenaltySublevelSet h _ x).mp hx
    exact mul_le_mul_of_nonneg_left hle hσ
  have hmin : IsMinOn (problem.nonsmoothExactPenalty h σ) s xσ :=
    hxσ.on_subset (Set.subset_univ s)
  simpa only [nonsmoothExactPenalty_apply, penalty, add_sub_cancel_right] using hmin.sub hpenalty

end MixedConstraintProblem

namespace MixedPenalty

/-- A strong distance kernel `h` and a positive weight `σ` give a mixed penalty with penalty
term `c ↦ σ * h c`. -/
def nonsmoothExact
    (problem : MixedConstraintProblem n m) (h : EuclideanSpace ℝ (Fin m) → ℝ)
    [IsStrongDistanceFunction h] (σ : ℝ) (hσ : 0 < σ) : MixedPenalty problem where
  penaltyTerm := fun c ↦ σ * h c
  penaltyTerm_zero := IsStrongDistanceFunction.mul_apply_zero h σ
  penaltyTerm_tendsto_atTop := IsStrongDistanceFunction.mul_tendsto_atTop h σ hσ

/-- Evaluating the mixed penalty built from a strong distance kernel and positive weight recovers
the nonsmooth exact penalty objective. -/
@[simp] theorem nonsmoothExact_apply
    (problem : MixedConstraintProblem n m) (h : EuclideanSpace ℝ (Fin m) → ℝ)
    [IsStrongDistanceFunction h] (σ : ℝ) (hσ : 0 < σ) (x : EuclideanSpace ℝ (Fin n)) :
    (nonsmoothExact problem h σ hσ).toFun x = problem.nonsmoothExactPenalty h σ x :=
  rfl

/-- A local minimizer on the whole decision space of the mixed nonsmooth exact penalty built
from a strong distance kernel and a positive weight also locally minimizes the original
objective on the feasible set if the kernel vanishes on its signed constraint-violation vector. -/
theorem isLocalMinOn_objective_of_nonsmoothExact
    (problem : MixedConstraintProblem n m) (h : EuclideanSpace ℝ (Fin m) → ℝ)
    [IsStrongDistanceFunction h] {σ : ℝ} (hσ : 0 < σ) {xBar : EuclideanSpace ℝ (Fin n)}
    (h_zero : h (problem.constraintViolation xBar) = 0)
    (h_localMin : IsLocalMinOn (nonsmoothExact problem h σ hσ).toFun Set.univ xBar) :
    IsLocalMinOn problem.objective problem.feasibleSet xBar := by
  have h_eval : (nonsmoothExact problem h σ hσ).toFun = problem.nonsmoothExactPenalty h σ :=
    funext (nonsmoothExact_apply problem h σ hσ)
  rw [h_eval] at h_localMin
  exact problem.isLocalMinOn_objective_of_exactPenalty h h_zero h_localMin

end MixedPenalty

end ReasLib.Optimization.Constraints
