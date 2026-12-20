/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Constraints.InteriorPoint
public import ReasLib.Optimization.Constraints.InteriorPoint.LogBarrier
public import ReasLib.Optimization.Constraints.InteriorPoint.MixedConstraint
public import ReasLib.Optimization.Constraints.MixedAugmentedLagrangian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import ReasLib.Analysis.Convex.SelfConcordance.NegativeLog
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Field

/-!
# Barrier and augmented-Lagrangian minimizers on the orthant

The objective `x₀ - x₁ + x₁²` on the two-dimensional nonnegative orthant is minimized at
`(0, 1/2)`. This module computes the logarithmic barrier minimizer for every positive
parameter and proves that it converges to the constrained optimizer as the parameter
tends to infinity. It also computes an unconstrained minimizer of the augmented
Lagrangian with initial multiplier `(1, 1)` and identifies when this minimizer equals
the constrained optimizer.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 10.
-/

public section

noncomputable section

open Filter

namespace OrthantLinearQuadratic

/-- The objective is `x ↦ x 0 - x 1 + (x 1)^2`. -/
@[expose] def objective (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  x 0 - x 1 + (x 1) ^ (2 : ℕ)

/-- The two inequality constraints are the coordinate functions `x 0` and `x 1`. -/
@[expose] def constraint (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  x i

/-- The initial point is `(1, 1)ᵀ`. -/
@[expose] def initialPoint : EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.single 0 (1 : ℝ) +
    EuclideanSpace.single 1 (1 : ℝ)

/-- The interior-point penalty problem with the objective
`x 0 - x 1 + (x 1)^2`, the two nonnegativity constraints, and the logarithmic barrier
`c ↦ log (1 / c)`. -/
@[expose] def problem : InteriorPointPenaltyProblem (EuclideanSpace ℝ (Fin 2)) (Fin 2) where
  objective := objective
  constraint := constraint
  strictFeasibleSet_nonempty := by
    refine ⟨initialPoint, ?_⟩
    intro i
    fin_cases i <;> norm_num [initialPoint, constraint]
  barrier := LogBarrier.logReciprocal
  barrier_large_near_zero := LogBarrier.largeNearZero
  barrier_antitone := fun ⦃_ _⦄ hc₁ h ↦ LogBarrier.antitone hc₁ h

/-- Evaluating `problem.penaltyFunction σ x` gives the log-barrier
objective
`x 0 - x 1 + (x 1)^2 + (1 / σ) * (log (1 / x 0) + log (1 / x 1))`. -/
theorem penaltyFunction_apply (σ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    problem.penaltyFunction σ x =
      objective x +
        (1 / σ) *
          (LogBarrier.logReciprocal (constraint 0 x) +
            LogBarrier.logReciprocal (constraint 1 x)) := by
  simpa [problem, Fin.sum_univ_two] using
    InteriorPointPenaltyProblem.penaltyFunction_apply problem σ x

/-- Feasibility for `problem.feasibleSet` is exactly `x 0 ≥ 0` and
`x 1 ≥ 0`. -/
theorem mem_feasibleSet_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ problem.feasibleSet ↔ 0 ≤ x 0 ∧ 0 ≤ x 1 := by
  rw [InteriorPointPenaltyProblem.mem_feasibleSet_iff]
  exact Fin.forall_fin_two

/-- Strict feasibility for `problem.strictFeasibleSet` is exactly `x 0 > 0`
and `x 1 > 0`. -/
theorem mem_strictFeasibleSet_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ problem.strictFeasibleSet ↔ 0 < x 0 ∧ 0 < x 1 := by
  rw [InteriorPointPenaltyProblem.mem_strictFeasibleSet_iff]
  exact Fin.forall_fin_two

/-- The initial point `(1, 1)ᵀ` belongs to the strict feasible set. -/
theorem initialPoint_mem_strictFeasibleSet :
    initialPoint ∈ problem.strictFeasibleSet := by
  rw [mem_strictFeasibleSet_iff]
  norm_num [initialPoint]

/-- For positive barrier parameter `σ`, the log-barrier subproblem has the explicit minimizer
`(1 / σ, (1 + √(1 + 8 / σ)) / 4)`. -/
@[expose] def barrierMinimizer (σ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.single 0 (1 / σ) +
    EuclideanSpace.single 1 ((1 + Real.sqrt (1 + 8 / σ)) / 4)

/-- The constrained optimizer is `(0, 1 / 2)ᵀ`. -/
@[expose] def optimizer : EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.single 1 ((1 : ℝ) / 2)

/-- The explicit second-coordinate candidate is positive and
satisfies the quadratic stationarity identity `2 y^2 - y = 1 / σ`. -/
private lemma second_coordinate_quadratic {σ : ℝ} (hσ : 0 < σ) :
    let y : ℝ := (1 + Real.sqrt (1 + 8 / σ)) / 4
    0 < y ∧ 2 * y ^ (2 : ℕ) - y = 1 / σ := by
  let y : ℝ := (1 + Real.sqrt (1 + 8 / σ)) / 4
  have hy_def : y = (1 + Real.sqrt (1 + 8 / σ)) / 4 := rfl
  have hy_pos : 0 < y := by
    -- The explicit formula has positive numerator and denominator.
    rw [hy_def]
    positivity
  refine ⟨hy_pos, ?_⟩
  let s : ℝ := Real.sqrt (1 + 8 / σ)
  have hs : s ^ (2 : ℕ) = 1 + 8 / σ := by
    -- Replace `s^2` by the radicand.
    dsimp [s]
    exact Real.sq_sqrt (by positivity)
  -- Expand the quadratic expression and then collapse the square root term.
  calc
    2 * y ^ (2 : ℕ) - y = (s ^ (2 : ℕ) - 1) / 8 := by
      rw [hy_def, show Real.sqrt (1 + 8 / σ) = s by rfl]
      ring
    _ = ((1 + 8 / σ) - 1) / 8 := by rw [hs]
    _ = 1 / σ := by
      field_simp [hσ.ne']
      ring

/-- The first-coordinate scalar term of the log-barrier
objective is minimized at `t = 1 / σ`. -/
private lemma first_coordinate_term_minimized
    {σ t : ℝ} (hσ : 0 < σ) (ht : 0 < t) :
    (1 / σ) + (1 / σ) * Real.log σ ≤ t + (1 / σ) * Real.log (1 / t) := by
  have hmin := isMinOn_iff.mp (ConvexAnalysis.isMinOn_affineLogBarrier_inv hσ)
    t ht
  simp only [ConvexAnalysis.affineLogBarrier_apply] at hmin
  have hscaled := mul_le_mul_of_nonneg_left hmin (one_div_pos.mpr hσ).le
  have hcancel : (1 / σ) * σ = 1 := by field_simp [hσ.ne']
  calc
    (1 / σ) + (1 / σ) * Real.log σ =
        (1 / σ) * (σ * (1 / σ) - Real.log (1 / σ)) := by
      rw [mul_sub, ← mul_assoc, hcancel, one_mul]
      simp [one_div]
    _ ≤ (1 / σ) * (σ * t - Real.log t) := hscaled
    _ = t + (1 / σ) * Real.log (1 / t) := by
      rw [mul_sub, ← mul_assoc, hcancel, one_mul]
      simp [one_div, sub_eq_add_neg]

/-- The second-coordinate scalar term of the log-barrier
objective is minimized at `y = (1 + √(1 + 8 / σ)) / 4`. -/
private lemma second_coordinate_term_minimized
    {σ t : ℝ} (hσ : 0 < σ) (ht : 0 < t) :
    let y : ℝ := (1 + Real.sqrt (1 + 8 / σ)) / 4
    y ^ (2 : ℕ) - y + (1 / σ) * Real.log (1 / y) ≤
      t ^ (2 : ℕ) - t + (1 / σ) * Real.log (1 / t) := by
  let y : ℝ := (1 + Real.sqrt (1 + 8 / σ)) / 4
  have hy_data : 0 < y ∧ 2 * y ^ (2 : ℕ) - y = 1 / σ := second_coordinate_quadratic hσ
  obtain ⟨hy, hquad⟩ := hy_data
  have hstationary : 2 * 1 * y ^ 2 + (-1) * y = 1 / σ := by
    simpa [sub_eq_add_neg] using hquad
  have hmin := LogBarrier.isMinOn_quadratic_add_logReciprocal_of_stationary
    zero_lt_one (one_div_pos.mpr hσ) hy hstationary
  change y ^ 2 - y + (1 / σ) * Real.log (1 / y) ≤
    t ^ 2 - t + (1 / σ) * Real.log (1 / t)
  simpa only [LogBarrier.logReciprocal, one_mul, neg_one_mul, sub_eq_add_neg] using
    (isMinOn_iff.mp hmin t ht)

/-- The explicit barrier minimizer lies in the strict
feasible set for every positive barrier parameter. -/
lemma barrierMinimizer_mem_strictFeasibleSet
    {σ : ℝ} (hσ : 0 < σ) :
    barrierMinimizer σ ∈ problem.strictFeasibleSet := by
  have hy_data :
      0 < ((1 + Real.sqrt (1 + 8 / σ)) / 4 : ℝ) ∧
        2 * (((1 + Real.sqrt (1 + 8 / σ)) / 4 : ℝ) ^ (2 : ℕ)) -
          ((1 + Real.sqrt (1 + 8 / σ)) / 4 : ℝ) = 1 / σ := by
    simpa using (second_coordinate_quadratic hσ)
  rcases hy_data with ⟨hy_pos, -⟩
  -- Both coordinates of the explicit point are positive.
  rw [mem_strictFeasibleSet_iff]
  constructor
  · simpa [barrierMinimizer] using (one_div_pos.mpr hσ)
  · simpa [barrierMinimizer] using hy_pos

/-- The explicit barrier minimizer is the constrained
optimizer plus a horizontal `1 / σ` shift and a vertical barrier shift. -/
private lemma barrierMinimizer_eq_optimizer_add_shifts (σ : ℝ) :
    barrierMinimizer σ =
      optimizer +
        (1 / σ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        (((Real.sqrt (1 + 8 / σ) - 1) / 4 : ℝ)) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
  -- Compare the explicit points coordinatewise.
  apply PiLp.ext
  intro i
  fin_cases i <;> norm_num [barrierMinimizer, optimizer]
  ring

/-- For every positive barrier parameter `σ`, the logarithmic barrier
subproblem for minimizing `x 0 - x 1 + (x 1)^2` under `x 0 ≥ 0` and `x 1 ≥ 0` is minimized on
the strict feasible region at
`barrierMinimizer σ = (1 / σ, (1 + √(1 + 8 / σ)) / 4)`. -/
theorem isMinOn_barrierMinimizer
    (σ : ℝ) (hσ : 0 < σ) :
    IsMinOn
      (problem.penaltyFunction σ)
      problem.strictFeasibleSet
      (barrierMinimizer σ) := by
  refine isMinOn_iff.mpr ?_
  intro x hx
  rcases (mem_strictFeasibleSet_iff x).1 hx with ⟨hx0, hx1⟩
  let y : ℝ := (1 + Real.sqrt (1 + 8 / σ)) / 4
  have hFirst :
      (1 / σ) + (1 / σ) * Real.log σ ≤ x 0 + (1 / σ) * Real.log (1 / x 0) :=
    first_coordinate_term_minimized hσ hx0
  have hSecond :
      y ^ (2 : ℕ) - y + (1 / σ) * Real.log (1 / y) ≤
        x 1 ^ (2 : ℕ) - x 1 + (1 / σ) * Real.log (1 / x 1) := by
    simpa [y] using (second_coordinate_term_minimized hσ hx1)
  have hMinEval :
      problem.penaltyFunction σ (barrierMinimizer σ) =
        ((1 / σ) + (1 / σ) * Real.log σ) +
          (y ^ (2 : ℕ) - y + (1 / σ) * Real.log (1 / y)) := by
    -- Split the barrier objective at the explicit minimizer into the two scalar pieces.
    simp [penaltyFunction_apply, objective,
      barrierMinimizer, LogBarrier.logReciprocal,
      constraint, y]
    ring
  have hXEval :
      problem.penaltyFunction σ x =
        (x 0 + (1 / σ) * Real.log (1 / x 0)) +
          (x 1 ^ (2 : ℕ) - x 1 + (1 / σ) * Real.log (1 / x 1)) := by
    -- On a strict-feasible point, the barrier objective also separates by coordinates.
    simp [penaltyFunction_apply, objective,
      LogBarrier.logReciprocal, constraint]
    ring
  calc
    problem.penaltyFunction σ (barrierMinimizer σ)
        = ((1 / σ) + (1 / σ) * Real.log σ) +
            (y ^ (2 : ℕ) - y + (1 / σ) * Real.log (1 / y)) := hMinEval
    _ ≤ (x 0 + (1 / σ) * Real.log (1 / x 0)) +
          (x 1 ^ (2 : ℕ) - x 1 + (1 / σ) * Real.log (1 / x 1)) :=
        add_le_add hFirst hSecond
    _ = problem.penaltyFunction σ x := hXEval.symm

/-- At `σ = 1`, the explicit barrier minimizer is the initial point `(1, 1)ᵀ`. -/
theorem barrierMinimizer_one_eq_initialPoint :
    barrierMinimizer 1 = initialPoint := by
  have hsqrt : Real.sqrt 9 = 3 := by
    -- Identify the square root in the explicit second coordinate.
    have hsq : (Real.sqrt 9) ^ (2 : ℕ) = 9 := by
      nlinarith [Real.sq_sqrt (by positivity : 0 ≤ (9 : ℝ))]
    have hnonneg : 0 ≤ Real.sqrt 9 := Real.sqrt_nonneg 9
    nlinarith
  have hsqrt1 : Real.sqrt (1 + 8 : ℝ) = 3 := by
    norm_num
    exact hsqrt
  -- Compare the two points coordinatewise.
  apply PiLp.ext
  intro i
  fin_cases i
  · norm_num [barrierMinimizer, initialPoint]
  · calc
      barrierMinimizer 1 1 = ((1 + Real.sqrt (1 + 8 : ℝ)) / 4 : ℝ) := by
        simp [barrierMinimizer]
      _ = 1 := by
        rw [hsqrt1]
        norm_num
      _ = initialPoint 1 := by
        simp [initialPoint]

/-- The original constrained problem is minimized at `(0, 1 / 2)ᵀ`. -/
theorem isMinOn_optimizer :
    IsMinOn
      problem.objective
      problem.feasibleSet
      optimizer := by
  rw [isMinOn_iff]
  intro x hx
  rcases (mem_feasibleSet_iff x).1 hx with ⟨hx0, hx1⟩
  calc
    problem.objective optimizer = -((1 : ℝ) / 4) := by
      -- Evaluate the source objective at the explicit optimizer.
      simp [problem, objective,
        optimizer]
      norm_num
    _ ≤ x 0 + (x 1 - (1 : ℝ) / 2) ^ (2 : ℕ) - (1 : ℝ) / 4 := by
      -- The feasible objective is a nonnegative square plus the nonnegative term `x 0`.
      have hxSquare : 0 ≤ (x 1 - (1 : ℝ) / 2) ^ (2 : ℕ) := sq_nonneg _
      nlinarith
    _ = problem.objective x := by
      -- Complete the square in the second coordinate.
      simp [problem, objective]
      ring

/-- The explicit log-barrier minimizers converge to the constrained optimizer as `σ → +∞`. -/
theorem barrierMinimizer_tendsto :
    Tendsto barrierMinimizer atTop (nhds optimizer) := by
  have hInv : Tendsto (fun σ : ℝ ↦ 1 / σ) atTop (nhds 0) := by
    -- The horizontal shift is the usual reciprocal decay.
    simpa [one_div] using
      (tendsto_inv_atTop_zero : Tendsto (fun r : ℝ ↦ r⁻¹) atTop (nhds 0))
  have hFirstVec :
      Tendsto (fun σ : ℝ ↦ (1 / σ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) atTop
        (nhds ((0 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) :=
    hInv.smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
  have hEightInv : Tendsto (fun σ : ℝ ↦ 8 / σ) atTop (nhds 0) := by
    -- The square-root radicand approaches `1`.
    simpa [div_eq_mul_inv, one_div, mul_comm, mul_left_comm, mul_assoc] using
      (hInv.const_mul (8 : ℝ))
  have hInside : Tendsto (fun σ : ℝ ↦ (1 : ℝ) + 8 / σ) atTop (nhds (1 : ℝ)) := by
    simpa using
      ((tendsto_const_nhds : Tendsto (fun _ : ℝ ↦ (1 : ℝ)) atTop (nhds (1 : ℝ))).add hEightInv)
  have hSqrt : Tendsto (fun σ : ℝ ↦ Real.sqrt (1 + 8 / σ)) atTop (nhds (Real.sqrt 1)) :=
    Filter.Tendsto.sqrt hInside
  have hSecondScalar :
      Tendsto (fun σ : ℝ ↦ ((Real.sqrt (1 + 8 / σ) - 1) / 4 : ℝ)) atTop (nhds 0) := by
    -- The vertical barrier shift is a continuous transform of the same reciprocal decay.
    have hShift :
        Tendsto (fun σ : ℝ ↦ Real.sqrt (1 + 8 / σ) - 1) atTop (nhds (Real.sqrt 1 - 1)) :=
      hSqrt.sub (tendsto_const_nhds : Tendsto (fun _ : ℝ ↦ (1 : ℝ)) atTop (nhds (1 : ℝ)))
    simpa [Real.sqrt_one, div_eq_mul_inv, one_div, mul_comm, mul_left_comm, mul_assoc] using
      (hShift.const_mul ((1 : ℝ) / 4))
  have hSecondVec :
      Tendsto
        (fun σ : ℝ ↦
          (((Real.sqrt (1 + 8 / σ) - 1) / 4 : ℝ)) •
            EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
        atTop
        (nhds ((0 : ℝ) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) :=
    hSecondScalar.smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
  have hShifts :
      Tendsto
        (fun σ : ℝ ↦
          (1 / σ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
            (((Real.sqrt (1 + 8 / σ) - 1) / 4 : ℝ)) •
              EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
        atTop
        (nhds
          ((0 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
            (0 : ℝ) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) :=
    hFirstVec.add hSecondVec
  have hTotal :
      Tendsto
        (fun σ : ℝ ↦
          optimizer +
            ((1 / σ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
              (((Real.sqrt (1 + 8 / σ) - 1) / 4 : ℝ)) •
                EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))
        atTop
        (nhds
          (optimizer +
            ((0 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
              (0 : ℝ) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))) :=
    (tendsto_const_nhds :
      Tendsto (fun _ : ℝ ↦ optimizer) atTop
        (nhds optimizer)).add hShifts
  have hpath : barrierMinimizer = fun σ : ℝ ↦
      optimizer + ((1 / σ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        ((Real.sqrt (1 + 8 / σ) - 1) / 4) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) := by
    funext σ
    simpa only [add_assoc] using barrierMinimizer_eq_optimizer_add_shifts σ
  rw [hpath]
  simpa only [zero_smul, add_zero] using hTotal

open scoped BigOperators

/-- The augmented-Lagrangian objective for the orthant problem with initial multiplier
(1, 1) and penalty vector σ. -/
@[expose] def initialAugmentedObjective
    (σ : EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  problem.toMixedConstraintProblem.augmentedLagrangian
    initialPoint σ x

/-- The initial augmented Lagrangian is the objective plus a sum over the two
inequality constraints at initial multiplier (1, 1). -/
theorem initialAugmentedObjective_eq
    (σ : EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) :
    initialAugmentedObjective σ x =
      objective x +
        ∑ i : Fin 2,
          if constraint i x <
              initialPoint i / σ i then
            (-(initialPoint i) * constraint i x +
              (1 / 2 : ℝ) * σ i * (constraint i x) ^ (2 : ℕ))
          else
            (-((1 / 2 : ℝ) * (initialPoint i) ^ (2 : ℕ) / σ i)) := by
  rw [initialAugmentedObjective,
    ReasLib.Optimization.Constraints.MixedConstraintProblem.augmentedLagrangian_eq]
  simp only [InteriorPointPenaltyProblem.toMixedConstraintProblem_eqCount, Nat.not_lt_zero,
    ite_false, InteriorPointPenaltyProblem.toMixedConstraintProblem_objective,
    InteriorPointPenaltyProblem.toMixedConstraintProblem_constraint]
  rfl

/-- The initial augmented-Lagrangian minimizer candidate has first coordinate zero.
Its second coordinate is 2 / (σ 1 + 2) for σ 1 ≤ 2 and 1 / 2 otherwise. -/
@[expose] def initialAugmentedMinimizer
    (σ : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.single 1 (if σ 1 ≤ 2 then 2 / (σ 1 + 2) else (1 / 2 : ℝ))

/-- The explicit minimizer candidate has second coordinate 2 / (σ 1 + 2) for σ 1 ≤ 2
and 1 / 2 otherwise, with first coordinate zero. -/
theorem initialAugmentedMinimizer_eq
    (σ : EuclideanSpace ℝ (Fin 2)) :
    initialAugmentedMinimizer σ =
      EuclideanSpace.single 1
        (if σ 1 ≤ 2 then 2 / (σ 1 + 2) else (1 / 2 : ℝ)) :=
  rfl

/-- The initial augmented Lagrangian separates into two scalar terms, each with
a quadratic branch below the reciprocal of its penalty coordinate. -/
lemma initialAugmentedObjective_split
    (σ x : EuclideanSpace ℝ (Fin 2)) :
    initialAugmentedObjective σ x =
      (if x 0 < 1 / σ 0 then
        (1 / 2 : ℝ) * σ 0 * (x 0) ^ (2 : ℕ)
      else
        x 0 - 1 / (2 * σ 0)) +
      (if x 1 < 1 / σ 1 then
        ((σ 1 + 2) / 2 : ℝ) * (x 1) ^ (2 : ℕ) - 2 * x 1
      else
        (x 1) ^ (2 : ℕ) - x 1 - 1 / (2 * σ 1)) := by
  rw [initialAugmentedObjective_eq, Fin.sum_univ_two]
  norm_num [objective, constraint, initialPoint]
  simp only [div_eq_mul_inv, one_mul]
  by_cases h0 : x 0 < (σ 0)⁻¹ <;> by_cases h1 : x 1 < (σ 1)⁻¹ <;>
    simp only [h0, h1, ite_true, ite_false] <;> ring

/-- For positive σ0, the first scalar term of the augmented objective is nonnegative. -/
private lemma first_augmented_block_nonneg
    {σ0 t : ℝ} (hσ0 : 0 < σ0) :
    0 ≤
      if t < 1 / σ0 then
        (1 / 2 : ℝ) * σ0 * t ^ (2 : ℕ)
      else
        t - 1 / (2 * σ0) := by
  by_cases ht : t < 1 / σ0
  · -- On the active branch, the block is a positive multiple of a square.
    have hnonneg : 0 ≤ (1 / 2 : ℝ) * σ0 * t ^ (2 : ℕ) := by positivity
    rw [ite_eq_left ht]
    exact hnonneg
  · -- On the constant branch, the threshold gives `t ≥ 1 / σ0`, leaving a positive gap.
    have hthreshold : 1 / σ0 ≤ t := le_of_not_gt ht
    have hgap : 0 ≤ t - 1 / σ0 := sub_nonneg.mpr hthreshold
    have hconst : 0 ≤ (1 : ℝ) / (2 * σ0) := by positivity
    have hsum : 0 ≤ (t - 1 / σ0) + 1 / (2 * σ0) := add_nonneg hgap hconst
    have hrearrange : t - 1 / (2 * σ0) = (t - 1 / σ0) + 1 / (2 * σ0) := by
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    rw [ite_eq_right ht, hrearrange]
    exact hsum

/-- For 0 < σ1 ≤ 2, the second scalar term is bounded below by −2 / (σ1 + 2). -/
private lemma second_augmented_block_lower_bound_of_le_two
    {σ1 t : ℝ} (hσ1 : 0 < σ1) (hσ1_le_two : σ1 ≤ 2) :
    -(2 / (σ1 + 2 : ℝ)) ≤
      if t < 1 / σ1 then
        ((σ1 + 2) / 2 : ℝ) * t ^ (2 : ℕ) - 2 * t
      else
        t ^ (2 : ℕ) - t - 1 / (2 * σ1) := by
  by_cases ht : t < 1 / σ1
  · -- On the active branch, complete the square around the minimizer `2 / (σ1 + 2)`.
    have hsquare :
        0 ≤ ((σ1 + 2) / 2 : ℝ) * (t - 2 / (σ1 + 2)) ^ (2 : ℕ) := by
      have hcoef : 0 ≤ ((σ1 + 2) / 2 : ℝ) := by linarith
      exact mul_nonneg hcoef (sq_nonneg _)
    have hcompleted :
        ((σ1 + 2) / 2 : ℝ) * t ^ (2 : ℕ) - 2 * t + 2 / (σ1 + 2) =
          ((σ1 + 2) / 2 : ℝ) * (t - 2 / (σ1 + 2)) ^ (2 : ℕ) := by
      field_simp [show (σ1 + 2 : ℝ) ≠ 0 by linarith]
      ring
    have hnonneg :
        0 ≤ ((σ1 + 2) / 2 : ℝ) * t ^ (2 : ℕ) - 2 * t + 2 / (σ1 + 2) := by
      rw [hcompleted]
      exact hsquare
    have hbound : -(2 / (σ1 + 2 : ℝ)) ≤ ((σ1 + 2) / 2 : ℝ) * t ^ (2 : ℕ) - 2 * t := by
      linarith
    rw [ite_eq_left ht]
    exact hbound
  · -- On the constant branch, the block is monotone on `[1 / σ1, ∞)`, so its minimum is at the boundary.
    let u : ℝ := 1 / σ1
    have hu_threshold : u ≤ t := by
      simpa [u] using (le_of_not_gt ht)
    have hu_half : (1 / 2 : ℝ) ≤ u := by
      simpa [u] using (one_div_le_one_div_of_le hσ1 hσ1_le_two)
    have hfactor1 : 0 ≤ t - u := sub_nonneg.mpr hu_threshold
    have hfactor2 : 0 ≤ t + u - 1 := by
      nlinarith
    have hmono : 0 ≤ (t - u) * (t + u - 1) := mul_nonneg hfactor1 hfactor2
    have htail : u ^ (2 : ℕ) - u ≤ t ^ (2 : ℕ) - t := by
      have hmono_eq :
          (t - u) * (t + u - 1) = t ^ (2 : ℕ) - t - (u ^ (2 : ℕ) - u) := by
        ring
      rw [hmono_eq] at hmono
      linarith
    have hboundary :
        -(2 / (σ1 + 2 : ℝ)) ≤ (1 / σ1) ^ (2 : ℕ) - 1 / σ1 - 1 / (2 * σ1) := by
      have hsq : 0 ≤ (σ1 - 2) ^ (2 : ℕ) := sq_nonneg (σ1 - 2)
      have hpos : 0 < σ1 + 2 := by positivity
      field_simp [hσ1, hpos]
      nlinarith only [hsq]
    have hbound :
        -(2 / (σ1 + 2 : ℝ)) ≤ t ^ (2 : ℕ) - t - 1 / (2 * σ1) := by
      have htail' : (1 / σ1) ^ (2 : ℕ) - 1 / σ1 - 1 / (2 * σ1) ≤
          t ^ (2 : ℕ) - t - 1 / (2 * σ1) := by
        simpa [u] using sub_le_sub_right htail (1 / (2 * σ1))
      exact le_trans hboundary htail'
    rw [ite_eq_right ht]
    exact hbound

/-- For 0 < σ1 ≤ 2, the second scalar term attains −2 / (σ1 + 2) at 2 / (σ1 + 2). -/
private lemma second_augmented_block_value_at_candidate_of_le_two
    {σ1 : ℝ} (hσ1 : 0 < σ1) (hσ1_le_two : σ1 ≤ 2) :
    (if 2 / (σ1 + 2) < 1 / σ1 then
      ((σ1 + 2) / 2 : ℝ) * (2 / (σ1 + 2)) ^ (2 : ℕ) - 2 * (2 / (σ1 + 2))
    else
      (2 / (σ1 + 2)) ^ (2 : ℕ) - 2 / (σ1 + 2) - 1 / (2 * σ1)) =
      -(2 / (σ1 + 2 : ℝ)) := by
  by_cases hlt : 2 / (σ1 + 2) < 1 / σ1
  · -- In the strict case, the active quadratic branch gives the value directly.
    rw [ite_eq_left hlt]
    field_simp [show (σ1 + 2 : ℝ) ≠ 0 by linarith]
    ring_nf
  · -- If the active-branch inequality fails while `σ1 ≤ 2`, then necessarily `σ1 = 2`.
    have hge : 1 / σ1 ≤ 2 / (σ1 + 2) := le_of_not_gt hlt
    have hσ1_eq_two : σ1 = 2 := by
      have hge' : σ1 + 2 ≤ 2 * σ1 := by
        have hpos : 0 < σ1 + 2 := by positivity
        simpa only [one_mul] using (div_le_div_iff₀ hσ1 hpos).mp hge
      linarith
    rw [ite_eq_right hlt]
    norm_num [hσ1_eq_two]

/-- For positive σ1 with 2 ≤ σ1, the second scalar term is bounded below by −1 / 4 − 1 / (2 * σ1). -/
private lemma second_augmented_block_lower_bound_of_two_le
    {σ1 t : ℝ} (hσ1 : 0 < σ1) (htwo_le_σ1 : 2 ≤ σ1) :
    (-1 / 4 : ℝ) - 1 / (2 * σ1) ≤
      if t < 1 / σ1 then
        ((σ1 + 2) / 2 : ℝ) * t ^ (2 : ℕ) - 2 * t
      else
        t ^ (2 : ℕ) - t - 1 / (2 * σ1) := by
  by_cases ht : t < 1 / σ1
  · -- On the active branch, first compare with `-2 / (σ1 + 2)`, then compare the two lower bounds.
    have hsquare :
        0 ≤ ((σ1 + 2) / 2 : ℝ) * (t - 2 / (σ1 + 2)) ^ (2 : ℕ) := by
      have hcoef : 0 ≤ ((σ1 + 2) / 2 : ℝ) := by linarith
      exact mul_nonneg hcoef (sq_nonneg _)
    have hcompleted :
        ((σ1 + 2) / 2 : ℝ) * t ^ (2 : ℕ) - 2 * t + 2 / (σ1 + 2) =
          ((σ1 + 2) / 2 : ℝ) * (t - 2 / (σ1 + 2)) ^ (2 : ℕ) := by
      field_simp [show (σ1 + 2 : ℝ) ≠ 0 by linarith]
      ring
    have hnonneg :
        0 ≤ ((σ1 + 2) / 2 : ℝ) * t ^ (2 : ℕ) - 2 * t + 2 / (σ1 + 2) := by
      rw [hcompleted]
      exact hsquare
    have hactive : -(2 / (σ1 + 2 : ℝ)) ≤ ((σ1 + 2) / 2 : ℝ) * t ^ (2 : ℕ) - 2 * t := by
      linarith
    have hcompare : (-1 / 4 : ℝ) - 1 / (2 * σ1) ≤ -(2 / (σ1 + 2 : ℝ)) := by
      have hsq : 0 ≤ (σ1 - 2) ^ (2 : ℕ) := sq_nonneg (σ1 - 2)
      have hpos : 0 < σ1 + 2 := by positivity
      field_simp [hσ1, hpos]
      nlinarith only [hsq]
    rw [ite_eq_left ht]
    exact le_trans hcompare hactive
  · -- On the constant branch, complete the square around `1 / 2`.
    have hsquare : 0 ≤ (t - 1 / 2) ^ (2 : ℕ) := sq_nonneg _
    have hcompleted : t ^ (2 : ℕ) - t + 1 / 4 = (t - 1 / 2) ^ (2 : ℕ) := by
      ring
    have hbound : (-1 / 4 : ℝ) - 1 / (2 * σ1) ≤ t ^ (2 : ℕ) - t - 1 / (2 * σ1) := by
      rw [← hcompleted] at hsquare
      linarith
    rw [ite_eq_right ht]
    exact hbound

/-- For coordinatewise positive penalties σ, the explicit candidate globally minimizes
the initial augmented Lagrangian. -/
theorem isMinOn_initialAugmentedMinimizer
    (σ : EuclideanSpace ℝ (Fin 2)) (hσ : ∀ i : Fin 2, 0 < σ i) :
    IsMinOn
      (initialAugmentedObjective σ)
      Set.univ
      (initialAugmentedMinimizer σ) := by
  refine isMinOn_iff.mpr ?_
  intro x _
  by_cases hσ₁ : σ 1 ≤ 2
  · -- In the first regime, the minimizer uses the active-branch critical point `2 / (σ 1 + 2)`.
    let m : EuclideanSpace ℝ (Fin 2) := initialAugmentedMinimizer σ
    have hfirst_x :
        0 ≤
          if x 0 < 1 / σ 0 then
            (1 / 2 : ℝ) * σ 0 * (x 0) ^ (2 : ℕ)
          else
            x 0 - 1 / (2 * σ 0) :=
      first_augmented_block_nonneg (hσ 0)
    have hsecond_x :
        -(2 / (σ 1 + 2 : ℝ)) ≤
          if x 1 < 1 / σ 1 then
            ((σ 1 + 2) / 2 : ℝ) * (x 1) ^ (2 : ℕ) - 2 * x 1
          else
            (x 1) ^ (2 : ℕ) - x 1 - 1 / (2 * σ 1) :=
      second_augmented_block_lower_bound_of_le_two (hσ 1) hσ₁
    have hm_eq :
        initialAugmentedObjective σ m = -(2 / (σ 1 + 2 : ℝ)) := by
      -- Evaluate the minimizer exactly: the first block is `0`, and the second is the value.
      rw [initialAugmentedObjective_split]
      have hm0 : m 0 = 0 := by
        simp [m, initialAugmentedMinimizer]
      have hm1 : m 1 = 2 / (σ 1 + 2) := by
        simp [m, initialAugmentedMinimizer, hσ₁]
      have hσ0_inv : 0 < 1 / σ 0 := one_div_pos.mpr (hσ 0)
      have hfirst_m :
          (if m 0 < 1 / σ 0 then
            (1 / 2 : ℝ) * σ 0 * (m 0) ^ (2 : ℕ)
          else
            m 0 - 1 / (2 * σ 0)) = 0 := by
        rw [hm0, ite_eq_left hσ0_inv]
        ring
      have hsecond_m :
          (if m 1 < 1 / σ 1 then
            ((σ 1 + 2) / 2 : ℝ) * (m 1) ^ (2 : ℕ) - 2 * m 1
          else
            (m 1) ^ (2 : ℕ) - m 1 - 1 / (2 * σ 1)) =
            -(2 / (σ 1 + 2 : ℝ)) := by
        rw [hm1]
        simpa using
          second_augmented_block_value_at_candidate_of_le_two (hσ 1) hσ₁
      rw [hfirst_m, hsecond_m]
      ring
    have hlower_x :
        -(2 / (σ 1 + 2 : ℝ)) ≤ initialAugmentedObjective σ x := by
      -- Reassemble the two scalar lower bounds for the arbitrary comparison point `x`.
      rw [initialAugmentedObjective_split]
      linarith
    calc
      initialAugmentedObjective σ
          (initialAugmentedMinimizer σ)
        = -(2 / (σ 1 + 2 : ℝ)) := by simpa [m] using hm_eq
      _ ≤ initialAugmentedObjective σ x := hlower_x
  · -- After the threshold `σ 1 ≥ 2`, the minimizer has already reached the constrained optimizer coordinate `1 / 2`.
    let m : EuclideanSpace ℝ (Fin 2) := initialAugmentedMinimizer σ
    have htwo_le_σ₁ : 2 ≤ σ 1 := by linarith
    have hfirst_x :
        0 ≤
          if x 0 < 1 / σ 0 then
            (1 / 2 : ℝ) * σ 0 * (x 0) ^ (2 : ℕ)
          else
            x 0 - 1 / (2 * σ 0) :=
      first_augmented_block_nonneg (hσ 0)
    have hsecond_x :
        (-1 / 4 : ℝ) - 1 / (2 * σ 1) ≤
          if x 1 < 1 / σ 1 then
            ((σ 1 + 2) / 2 : ℝ) * (x 1) ^ (2 : ℕ) - 2 * x 1
          else
            (x 1) ^ (2 : ℕ) - x 1 - 1 / (2 * σ 1) :=
      second_augmented_block_lower_bound_of_two_le (hσ 1) htwo_le_σ₁
    have hm_eq :
        initialAugmentedObjective σ m =
          (-1 / 4 : ℝ) - 1 / (2 * σ 1) := by
      -- At `t = 1 / 2`, the second block is already on the constant branch.
      rw [initialAugmentedObjective_split]
      have hm0 : m 0 = 0 := by
        simp [m, initialAugmentedMinimizer]
      have hm1 : m 1 = (1 / 2 : ℝ) := by
        simp [m, initialAugmentedMinimizer, hσ₁]
      have hσ0_inv : 0 < 1 / σ 0 := one_div_pos.mpr (hσ 0)
      have hhalf_not_lt : ¬ (1 / 2 : ℝ) < 1 / σ 1 := by
        have hhalf_le : (1 / σ 1 : ℝ) ≤ 1 / 2 := by
          simpa using (one_div_le_one_div_of_le (show (0 : ℝ) < 2 by norm_num) htwo_le_σ₁)
        exact not_lt_of_ge hhalf_le
      have hfirst_m :
          (if m 0 < 1 / σ 0 then
            (1 / 2 : ℝ) * σ 0 * (m 0) ^ (2 : ℕ)
          else
            m 0 - 1 / (2 * σ 0)) = 0 := by
        rw [hm0, ite_eq_left hσ0_inv]
        ring
      have hsecond_m :
          (if m 1 < 1 / σ 1 then
            ((σ 1 + 2) / 2 : ℝ) * (m 1) ^ (2 : ℕ) - 2 * m 1
          else
            (m 1) ^ (2 : ℕ) - m 1 - 1 / (2 * σ 1)) =
            (-1 / 4 : ℝ) - 1 / (2 * σ 1) := by
        rw [hm1, ite_eq_right hhalf_not_lt]
        ring
      rw [hfirst_m, hsecond_m]
      ring
    have hlower_x :
        (-1 / 4 : ℝ) - 1 / (2 * σ 1) ≤ initialAugmentedObjective σ x := by
      -- Reassemble the two scalar lower bounds for the arbitrary comparison point `x`.
      rw [initialAugmentedObjective_split]
      linarith
    calc
      initialAugmentedObjective σ
          (initialAugmentedMinimizer σ)
        = (-1 / 4 : ℝ) - 1 / (2 * σ 1) := by simpa [m] using hm_eq
      _ ≤ initialAugmentedObjective σ x := hlower_x

/-- If 2 ≤ σ 1, the initial augmented-Lagrangian minimizer candidate equals
the constrained optimizer (0, 1 / 2). -/
theorem initialAugmentedMinimizer_eq_optimizer_of_two_le
    (σ : EuclideanSpace ℝ (Fin 2)) (hσ₁ : 2 ≤ σ 1) :
    initialAugmentedMinimizer σ = optimizer := by
  -- Once `σ 1` passes the threshold, the explicit minimizer is exactly `(0, 1 / 2)`.
  apply PiLp.ext
  intro i
  fin_cases i
  · simp [initialAugmentedMinimizer, optimizer]
  · by_cases hle : σ 1 ≤ 2
    · have hEq : σ 1 = 2 := by linarith
      norm_num [initialAugmentedMinimizer, optimizer, hEq]
    · simp [initialAugmentedMinimizer, optimizer, hle]

/-- For positive barrier parameter τ, both coordinates of the logarithmic
barrier minimizer are strictly positive. -/
theorem barrierMinimizer_positive
    (τ : ℝ) (hτ : 0 < τ) :
    0 < barrierMinimizer τ 0 ∧
      0 < barrierMinimizer τ 1 := by
  exact (mem_strictFeasibleSet_iff (barrierMinimizer τ)).mp
    (barrierMinimizer_mem_strictFeasibleSet hτ)

end OrthantLinearQuadratic
