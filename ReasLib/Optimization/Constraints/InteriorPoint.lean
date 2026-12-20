/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Constraints.FeasibleSet
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith

/-!
# Interior-point barrier problems

An interior-point barrier subproblem minimizes the objective plus the reciprocal of a
positive parameter times a sum of barrier terms on the strictly feasible set. The barrier
is nonincreasing on positive slacks and diverges as a slack approaches zero. As the
parameter increases, the attained barrier sum is nondecreasing and the original objective
is nonincreasing. If the barrier takes positive values on positive slacks, the attained
penalized value is also nonincreasing.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 10.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

variable {Point : Type*} {ι : Type*} [Fintype ι]

/-- An interior-point penalty problem on a decision space
`Point` with finitely many inequality constraints indexed by `ι` consists of an objective `f`,
constraint functions `cᵢ`, a nonempty strict feasible region `{x | ∀ i, 0 < cᵢ(x)}`, and a
barrier term `h` that grows arbitrarily large as `c → 0+` and is nonincreasing on positive
arguments. For a positive parameter `σ`, the barrier subproblem minimizes
`f x + (1 / σ) * ∑ i, h (cᵢ x)` over the strict feasible region. -/
structure InteriorPointPenaltyProblem (Point : Type*) (ι : Type*) [Fintype ι] where
  objective : Point → ℝ
  constraint : ι → Point → ℝ
  strictFeasibleSet_nonempty : Set.Nonempty {x : Point | ∀ i : ι, 0 < constraint i x}
  barrier : ℝ → ℝ
  barrier_large_near_zero :
    ∀ R : ℝ, ∃ δ > 0, ∀ ⦃c : ℝ⦄, 0 < c → c < δ → R < barrier c
  barrier_antitone :
    ∀ ⦃c₁ c₂ : ℝ⦄, 0 < c₁ → c₁ < c₂ → barrier c₂ ≤ barrier c₁

namespace InteriorPointPenaltyProblem

/-- The feasible set of `problem` is cut out by the inequalities `cᵢ(x) ≥ 0`. -/
def feasibleSet (problem : InteriorPointPenaltyProblem Point ι) : Set Point :=
  {x | ∀ i : ι, 0 ≤ problem.constraint i x}

/-- The strict feasible set consists of points at which every constraint slack is positive. -/
def strictFeasibleSet (problem : InteriorPointPenaltyProblem Point ι) : Set Point :=
  {x | ∀ i : ι, 0 < problem.constraint i x}

/-- Membership in `problem.feasibleSet` is exactly the conjunction of the weak inequalities
`cᵢ(x) ≥ 0`. -/
theorem mem_feasibleSet_iff
    (problem : InteriorPointPenaltyProblem Point ι) (x : Point) :
    x ∈ problem.feasibleSet ↔ ∀ i : ι, 0 ≤ problem.constraint i x :=
  Iff.rfl

/-- Membership in `problem.strictFeasibleSet` is exactly the conjunction of the strict
inequalities `cᵢ(x) > 0`. -/
theorem mem_strictFeasibleSet_iff
    (problem : InteriorPointPenaltyProblem Point ι) (x : Point) :
    x ∈ problem.strictFeasibleSet ↔ ∀ i : ι, 0 < problem.constraint i x :=
  Iff.rfl

/-- Weak feasibility is equivalently given by requiring each negated slack to be nonpositive. -/
theorem feasibleSet_eq_inequality_feasible_set
    (problem : InteriorPointPenaltyProblem Point ι) :
    problem.feasibleSet = inequality_feasible_set (fun i x ↦ -problem.constraint i x) := by
  ext x
  simp only [mem_feasibleSet_iff, mem_inequality_feasible_set, neg_nonpos]

/-- Strict feasibility is equivalently given by requiring each negated slack to be negative. -/
theorem strictFeasibleSet_eq_strict_inequality_feasible_set
    (problem : InteriorPointPenaltyProblem Point ι) :
    problem.strictFeasibleSet =
      strict_inequality_feasible_set (fun i x ↦ -problem.constraint i x) := by
  ext x
  simp only [mem_strictFeasibleSet_iff, mem_strict_inequality_feasible_set, neg_lt_zero]

/-- Every strictly feasible point is feasible. -/
theorem strictFeasibleSet_subset_feasibleSet
    (problem : InteriorPointPenaltyProblem Point ι) :
    problem.strictFeasibleSet ⊆ problem.feasibleSet := by
  intro x hx i
  exact le_of_lt (hx i)

/-- The barrier sum at `x` is `∑ i, h (cᵢ(x))`. -/
def barrierSum (problem : InteriorPointPenaltyProblem Point ι) (x : Point) : ℝ := by
  classical
  exact ∑ i : ι, problem.barrier (problem.constraint i x)

/-- Evaluating `problem.barrierSum x` expands to the sum `∑ i, h (cᵢ(x))`. -/
theorem barrierSum_apply
    (problem : InteriorPointPenaltyProblem Point ι) (x : Point) :
    problem.barrierSum x = ∑ i : ι, problem.barrier (problem.constraint i x) := by
  classical
  simp [barrierSum]

/-- The barrier objective `Pσ` attached to `problem` is the expression
`f x + (1 / σ) * ∑ i, h (cᵢ x)`, defined for every real `σ` and every point `x`. -/
def penaltyFunction (problem : InteriorPointPenaltyProblem Point ι) (σ : ℝ) (x : Point) : ℝ :=
  problem.objective x + (1 / σ) * problem.barrierSum x

/-- Evaluating `problem.penaltyFunction σ` expands to the formula
`f x + (1 / σ) * ∑ i, h (cᵢ x)`. -/
theorem penaltyFunction_apply
    (problem : InteriorPointPenaltyProblem Point ι) (σ : ℝ) (x : Point) :
    problem.penaltyFunction σ x =
      problem.objective x + (1 / σ) * ∑ i : ι, problem.barrier (problem.constraint i x) := by
  classical
  simp [penaltyFunction, barrierSum]

/-- For `σ > 0`, let `xσ` minimize the penalty objective on the strict feasible set.
If every point with barrier sum at most `problem.barrierSum xσ` is strictly feasible,
then `xσ` minimizes the original objective on that entire barrier sublevel set. -/
theorem objective_isMinOn_barrierSublevel
    (problem : InteriorPointPenaltyProblem Point ι)
    {σ : ℝ} (hσ : 0 < σ) (xσ : Point)
    (hxσ : IsMinOn (problem.penaltyFunction σ) problem.strictFeasibleSet xσ)
    (h_budget_strict :
      ∀ ⦃x : Point⦄,
        problem.barrierSum x ≤ problem.barrierSum xσ → x ∈ problem.strictFeasibleSet) :
    IsMinOn problem.objective {x | problem.barrierSum x ≤ problem.barrierSum xσ} xσ := by
  refine isMinOn_iff.mpr ?_
  intro x hx
  have hpenalty := (isMinOn_iff.mp hxσ) x (h_budget_strict hx)
  have hpenalty' :
      problem.objective xσ + (1 / σ) * problem.barrierSum xσ ≤
        problem.objective x + (1 / σ) * problem.barrierSum x := by
    simpa [penaltyFunction] using hpenalty
  have hscaled :
      (1 / σ) * problem.barrierSum x ≤ (1 / σ) * problem.barrierSum xσ :=
    mul_le_mul_of_nonneg_left hx (one_div_nonneg.mpr hσ.le)
  linarith

/-- `problem.HasPositiveBarrierValues` records the optional condition `h(c) > 0` for all
`c > 0`. -/
def HasPositiveBarrierValues (problem : InteriorPointPenaltyProblem Point ι) : Prop :=
  ∀ ⦃c : ℝ⦄, 0 < c → 0 < problem.barrier c

/-- Unfolding `problem.HasPositiveBarrierValues` gives positivity of the barrier term on the
positive half-line. -/
theorem hasPositiveBarrierValues_iff
    (problem : InteriorPointPenaltyProblem Point ι) :
    problem.HasPositiveBarrierValues ↔ ∀ ⦃c : ℝ⦄, 0 < c → 0 < problem.barrier c :=
  Iff.rfl

section

variable (problem : InteriorPointPenaltyProblem Point ι) (x : ℝ → Point)

private theorem barrierSum_nonneg
    (hpositive : problem.HasPositiveBarrierValues)
    {x : Point} (hx : x ∈ problem.strictFeasibleSet) :
    0 ≤ problem.barrierSum x := by
  classical
  rw [problem.barrierSum_apply]
  exact Finset.sum_nonneg fun i _ ↦ le_of_lt (hpositive (hx i))

/-- If the barrier is positive on positive slacks and `x σ` is a strictly
feasible minimizer for each `σ > 0`, then the attained penalty value
`problem.penaltyFunction σ (x σ)` is antitone in the positive barrier parameter. -/
theorem penaltyValue_antitone
    (hpositive : problem.HasPositiveBarrierValues)
    (hx : ∀ {σ : ℝ}, 0 < σ →
      x σ ∈ problem.strictFeasibleSet ∧
        IsMinOn (problem.penaltyFunction σ) problem.strictFeasibleSet (x σ))
    {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₁₂ : σ₁ < σ₂) :
    problem.penaltyFunction σ₂ (x σ₂) ≤ problem.penaltyFunction σ₁ (x σ₁) := by
  have hσ₂ : 0 < σ₂ := lt_trans hσ₁ hσ₁₂
  have hmin₂₁ :=
    (isMinOn_iff.mp (hx hσ₂).2) (x σ₁) (hx hσ₁).1
  have hmin₂₁' :
      problem.objective (x σ₂) + (1 / σ₂) * problem.barrierSum (x σ₂) ≤
        problem.objective (x σ₁) + (1 / σ₂) * problem.barrierSum (x σ₁) := by
    simpa [InteriorPointPenaltyProblem.penaltyFunction] using hmin₂₁
  have hbarrier :
      (1 / σ₂) * problem.barrierSum (x σ₁) ≤
        (1 / σ₁) * problem.barrierSum (x σ₁) := by
    have h_inv : 1 / σ₂ ≤ 1 / σ₁ := (one_div_lt_one_div_of_lt hσ₁ hσ₁₂).le
    exact mul_le_mul_of_nonneg_right h_inv
      (barrierSum_nonneg problem hpositive (hx hσ₁).1)
  change problem.objective (x σ₂) + (1 / σ₂) * problem.barrierSum (x σ₂) ≤
      problem.objective (x σ₁) + (1 / σ₁) * problem.barrierSum (x σ₁)
  linarith

/-- If `x σ` is a strictly feasible minimizer of the barrier objective for each
`σ > 0`, then the barrier sum `problem.barrierSum (x σ)` is monotone in the
positive barrier parameter. -/
theorem barrierSum_monotone
    (hx : ∀ {σ : ℝ}, 0 < σ →
      x σ ∈ problem.strictFeasibleSet ∧
        IsMinOn (problem.penaltyFunction σ) problem.strictFeasibleSet (x σ))
    {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₁₂ : σ₁ < σ₂) :
    problem.barrierSum (x σ₂) ≥ problem.barrierSum (x σ₁) := by
  have hσ₂ : 0 < σ₂ := lt_trans hσ₁ hσ₁₂
  have hmin₁₂ :=
    (isMinOn_iff.mp (hx hσ₁).2) (x σ₂) (hx hσ₂).1
  have hmin₂₁ :=
    (isMinOn_iff.mp (hx hσ₂).2) (x σ₁) (hx hσ₁).1
  have hmin₁₂' :
      problem.objective (x σ₁) + (1 / σ₁) * problem.barrierSum (x σ₁) ≤
        problem.objective (x σ₂) + (1 / σ₁) * problem.barrierSum (x σ₂) := by
    simpa [InteriorPointPenaltyProblem.penaltyFunction] using hmin₁₂
  have hmin₂₁' :
      problem.objective (x σ₂) + (1 / σ₂) * problem.barrierSum (x σ₂) ≤
        problem.objective (x σ₁) + (1 / σ₂) * problem.barrierSum (x σ₁) := by
    simpa [InteriorPointPenaltyProblem.penaltyFunction] using hmin₂₁
  have hproduct :
      0 ≤
        (1 / σ₁ - 1 / σ₂) *
          (problem.barrierSum (x σ₂) - problem.barrierSum (x σ₁)) := by
    nlinarith
  have hcoeff : 0 < 1 / σ₁ - 1 / σ₂ := by
    have h_inv : 1 / σ₂ < 1 / σ₁ := one_div_lt_one_div_of_lt hσ₁ hσ₁₂
    linarith
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hproduct hcoeff)

/-- If `x σ` is a strictly feasible minimizer of the barrier objective for each
`σ > 0`, then the original objective `problem.objective (x σ)` is antitone
in the positive barrier parameter. -/
theorem objective_antitone
    (hx : ∀ {σ : ℝ}, 0 < σ →
      x σ ∈ problem.strictFeasibleSet ∧
        IsMinOn (problem.penaltyFunction σ) problem.strictFeasibleSet (x σ))
    {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₁₂ : σ₁ < σ₂) :
    problem.objective (x σ₂) ≤ problem.objective (x σ₁) := by
  have hσ₂ : 0 < σ₂ := lt_trans hσ₁ hσ₁₂
  have hbarrier :=
    barrierSum_monotone problem x hx hσ₁ hσ₁₂
  have hmin₂₁ :=
    (isMinOn_iff.mp (hx hσ₂).2) (x σ₁) (hx hσ₁).1
  have hmin₂₁' :
      problem.objective (x σ₂) + (1 / σ₂) * problem.barrierSum (x σ₂) ≤
        problem.objective (x σ₁) + (1 / σ₂) * problem.barrierSum (x σ₁) := by
    simpa [InteriorPointPenaltyProblem.penaltyFunction] using hmin₂₁
  have hscaled :
      (1 / σ₂) * problem.barrierSum (x σ₁) ≤
        (1 / σ₂) * problem.barrierSum (x σ₂) := by
    have hσ₂_inv_nonneg : 0 ≤ 1 / σ₂ := one_div_nonneg.mpr hσ₂.le
    exact mul_le_mul_of_nonneg_left hbarrier hσ₂_inv_nonneg
  linarith

end

end InteriorPointPenaltyProblem
