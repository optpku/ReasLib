/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Constraints.InteriorPoint
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Reciprocal barriers

The reciprocal barrier is positive for positive slacks and diverges as a
slack approaches zero from above. The penalty objective adds the sum of the
reciprocal slacks divided by the positive parameter. Along strictly feasible
global minimizers of these subproblems, increasing the parameter makes the
original objective and the penalty objective nonincreasing, while the
unscaled barrier sum is nondecreasing.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 10.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace InteriorPointPenaltyProblem

variable {Point : Type*} {ι : Type*} [Fintype ι]

private theorem one_div_large_near_zero :
    ∀ R : ℝ, ∃ δ > 0, ∀ ⦃c : ℝ⦄, 0 < c → c < δ → R < 1 / c := by
  intro R
  refine ⟨1 / (max R 0 + 1), one_div_pos.mpr (by positivity), ?_⟩
  intro c hc hδ
  have hR : R < max R 0 + 1 := by
    nlinarith [le_max_left R 0]
  have hinv : max R 0 + 1 < 1 / c := by
    simpa [one_div] using one_div_lt_one_div_of_lt hc hδ
  exact lt_trans hR hinv

/-- Construct an interior-point penalty problem from an objective and a finite family of
constraint slacks with a nonempty strict feasible set. Its barrier is the real reciprocal
`1 / c` at every slack `c`. -/
def ofReciprocal
    (objective : Point → ℝ) (constraint : ι → Point → ℝ)
    (hstrictFeasible : Set.Nonempty {x : Point | ∀ i : ι, 0 < constraint i x}) :
    InteriorPointPenaltyProblem Point ι where
  objective := objective
  constraint := constraint
  strictFeasibleSet_nonempty := hstrictFeasible
  barrier := fun c ↦ 1 / c
  barrier_large_near_zero := by
    exact one_div_large_near_zero
  barrier_antitone := by
    intro c₁ c₂ hc₁ h
    exact one_div_le_one_div_of_le hc₁ h.le

/-- The reciprocal barrier is positive at every positive slack. -/
theorem ofReciprocal_hasPositiveBarrierValues
    (objective : Point → ℝ) (constraint : ι → Point → ℝ)
    (hstrictFeasible : Set.Nonempty {x : Point | ∀ i : ι, 0 < constraint i x}) :
    InteriorPointPenaltyProblem.HasPositiveBarrierValues
      (ofReciprocal objective constraint hstrictFeasible) := by
  intro c hc
  simpa [ofReciprocal] using one_div_pos.mpr hc

/-- At every real parameter and every point, the reciprocal penalty is the objective plus the
sum of reciprocal slacks scaled by the reciprocal parameter. -/
theorem ofReciprocal_penaltyFunction_apply
    (objective : Point → ℝ) (constraint : ι → Point → ℝ)
    (hstrictFeasible : Set.Nonempty {y : Point | ∀ i : ι, 0 < constraint i y})
    (σ : ℝ) (y : Point) :
    (ofReciprocal objective constraint hstrictFeasible).penaltyFunction σ y =
      objective y + (1 / σ) * ∑ i : ι, 1 / constraint i y :=
  penaltyFunction_apply (ofReciprocal objective constraint hstrictFeasible) σ y

private theorem reciprocalStrictFeasibleSet_nonempty
    (objective : Point → ℝ) (constraint : ι → Point → ℝ) (x : ℝ → Point)
    (hx : ∀ {σ : ℝ}, 0 < σ →
      x σ ∈ {y : Point | ∀ i : ι, 0 < constraint i y} ∧
        IsMinOn
          (fun y ↦ objective y + (1 / σ) * ∑ i : ι, 1 / constraint i y)
          {y : Point | ∀ i : ι, 0 < constraint i y}
          (x σ)) :
    Set.Nonempty {y : Point | ∀ i : ι, 0 < constraint i y} :=
  ⟨x 1, (hx zero_lt_one).1⟩

private theorem ofReciprocal_minimizer
    (objective : Point → ℝ) (constraint : ι → Point → ℝ) (x : ℝ → Point)
    (hstrictFeasible : Set.Nonempty {x : Point | ∀ i : ι, 0 < constraint i x})
    (hx : ∀ {σ : ℝ}, 0 < σ →
      x σ ∈ {y : Point | ∀ i : ι, 0 < constraint i y} ∧
        IsMinOn
          (fun y ↦ objective y + (1 / σ) * ∑ i : ι, 1 / constraint i y)
          {y : Point | ∀ i : ι, 0 < constraint i y}
          (x σ)) :
    ∀ {σ : ℝ}, 0 < σ →
      x σ ∈
          (ofReciprocal objective constraint hstrictFeasible).strictFeasibleSet ∧
        IsMinOn
          ((ofReciprocal objective constraint hstrictFeasible).penaltyFunction σ)
          (ofReciprocal objective constraint hstrictFeasible).strictFeasibleSet
          (x σ) := by
  intro σ hσ
  have hpenalty : (ofReciprocal objective constraint hstrictFeasible).penaltyFunction σ =
      (fun y ↦ objective y + (1 / σ) * ∑ i : ι, 1 / constraint i y) :=
    funext (ofReciprocal_penaltyFunction_apply objective constraint hstrictFeasible σ)
  refine ⟨(mem_strictFeasibleSet_iff _ _).2 (hx hσ).1, ?_⟩
  rw [hpenalty]
  exact (hx hσ).2

section

variable (objective : Point → ℝ) (constraint : ι → Point → ℝ)
variable (x : ℝ → Point)
variable
  (hx : ∀ {σ : ℝ}, 0 < σ →
    x σ ∈ {y : Point | ∀ i : ι, 0 < constraint i y} ∧
      IsMinOn
        (fun y ↦ objective y + (1 / σ) * ∑ i : ι, 1 / constraint i y)
        {y : Point | ∀ i : ι, 0 < constraint i y}
        (x σ))

include objective constraint x hx

/-- If `x σ` is a strictly feasible minimizer of the reciprocal-barrier subproblem for every
`σ > 0`, the attained penalty is nonincreasing as the positive parameter increases. -/
theorem reciprocalPenaltyValue_antitone
    {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₁₂ : σ₁ < σ₂) :
    objective (x σ₂) + (1 / σ₂) * ∑ i : ι, 1 / constraint i (x σ₂) ≤
      objective (x σ₁) + (1 / σ₁) * ∑ i : ι, 1 / constraint i (x σ₁) := by
  let hstrictFeasible :=
    reciprocalStrictFeasibleSet_nonempty objective constraint x hx
  simpa only [ofReciprocal_penaltyFunction_apply] using
    InteriorPointPenaltyProblem.penaltyValue_antitone
      (ofReciprocal objective constraint hstrictFeasible)
      x
      (ofReciprocal_hasPositiveBarrierValues
        objective constraint hstrictFeasible)
      (ofReciprocal_minimizer
        objective constraint x hstrictFeasible hx)
      hσ₁ hσ₁₂

/-- Along a path of strictly feasible minimizers of the reciprocal-barrier subproblem for every
`σ > 0`, the sum of reciprocal slacks is nondecreasing as the positive parameter increases. -/
theorem reciprocalBarrierSum_monotone
    {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₁₂ : σ₁ < σ₂) :
    (∑ i : ι, 1 / constraint i (x σ₁)) ≤
      ∑ i : ι, 1 / constraint i (x σ₂) := by
  let hstrictFeasible :=
    reciprocalStrictFeasibleSet_nonempty objective constraint x hx
  simpa [ofReciprocal, barrierSum_apply] using
    InteriorPointPenaltyProblem.barrierSum_monotone
      (ofReciprocal objective constraint hstrictFeasible)
      x
      (ofReciprocal_minimizer
        objective constraint x hstrictFeasible hx)
      hσ₁ hσ₁₂

/-- Along a path of strictly feasible minimizers of the reciprocal-barrier subproblem for every
`σ > 0`, the original objective value is nonincreasing as the positive parameter increases. -/
theorem reciprocalObjective_antitone
    {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₁₂ : σ₁ < σ₂) :
    objective (x σ₂) ≤ objective (x σ₁) := by
  let hstrictFeasible :=
    reciprocalStrictFeasibleSet_nonempty objective constraint x hx
  simpa [ofReciprocal] using
    InteriorPointPenaltyProblem.objective_antitone
      (ofReciprocal objective constraint hstrictFeasible)
      x
      (ofReciprocal_minimizer
        objective constraint x hstrictFeasible hx)
      hσ₁ hσ₁₂

end

end InteriorPointPenaltyProblem
