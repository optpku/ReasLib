/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

module

public import ReasLib.Optimization.Problems.IndexedConstraintProblem.Euclidean
public import ReasLib.Analysis.Calculus.Gradient.Euclidean
public import ReasLib.Analysis.Convex.SeparationCounterexample
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A cubic cusp where Abadie's constraint qualification fails

The origin minimizes the first coordinate on the region `0 ≤ x₁ ≤ x₀³`.
The positive tangent cone at the origin is the nonnegative horizontal ray,
while the linearized feasible directions fill the horizontal axis. Both
constraint gradients are vertical, so no linear combination of them yields
the horizontal objective gradient.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Section 8.2.
-/

@[expose] public section

noncomputable section

open scoped Pointwise
open ReasLib.Analysis.Convex (nonnegativeHorizontalRayFinTwo)

namespace ReasLib.Optimization.CubicCusp

/-- The objective is the first coordinate, `x ↦ x 0`. -/
def objective (x : Fin 2 → ℝ) : ℝ :=
  x 0

/-- The first inequality constraint is `x ↦ (x 0)^3 - x 1`. -/
def constraint1 (x : Fin 2 → ℝ) : ℝ :=
  (x 0) ^ (3 : ℕ) - x 1

/-- The second inequality constraint is `x ↦ x 1`. -/
def constraint2 (x : Fin 2 → ℝ) : ℝ :=
  x 1

/-- The inequality family assigns the cubic constraint to index `0` and the second coordinate to
index `1`. -/
def constraint : Fin 2 → (Fin 2 → ℝ) → ℝ :=
  Fin.cases constraint1 (fun _ ↦ constraint2)

/-- Minimize the first coordinate subject to `(x 0)^3 - x 1 ≥ 0` and `x 1 ≥ 0`, with no equality
constraints. -/
def problem :
    IndexedConstraintProblem (Fin 2) (Fin 2 → ℝ) ∅ Set.univ :=
  IndexedConstraintProblem.ofConstraints objective constraint (by simp) (by simp)

/-- A point is feasible exactly when both inequality functions are nonnegative. -/
theorem mem_feasibleSet_iff (x : Fin 2 → ℝ) :
    x ∈ problem.toMinimizationProblem.feasibleSet ↔
      0 ≤ constraint1 x ∧ 0 ≤ constraint2 x := by
  rw [problem.mem_feasibleSet_iff]
  constructor
  · rintro ⟨_, h⟩
    exact ⟨h 0 (Set.mem_univ _), h 1 (Set.mem_univ _)⟩
  · rintro ⟨h₀, h₁⟩
    refine ⟨by simp, ?_⟩
    intro i _
    fin_cases i
    · exact h₀
    · exact h₁

/-- The origin in the real two-coordinate decision space. -/
def solution : Fin 2 → ℝ :=
  0

/-- The origin transported to the Euclidean space used for the gradient computations. -/
def euclideanSolution : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 solution

/-- The horizontal axis consists of the vectors `(α, 0)` for all real `α`. -/
def horizontalAxis : Set (Fin 2 → ℝ) :=
  {d | ∃ α : ℝ, d = Pi.single 0 α}

/-- A feasible point has second coordinate between zero and the cubic of its first coordinate,
inclusive. -/
theorem mem_feasibleSet_iff_bounds (x : Fin 2 → ℝ) :
    x ∈ problem.toMinimizationProblem.feasibleSet ↔
      0 ≤ x 1 ∧ x 1 ≤ x 0 ^ (3 : ℕ) := by
  rw [mem_feasibleSet_iff]
  exact ⟨fun ⟨h₀, h₁⟩ ↦ ⟨h₁, sub_nonneg.mp h₀⟩,
    fun ⟨h₁, h₀⟩ ↦ ⟨sub_nonneg.mpr h₀, h₁⟩⟩

/-- Every feasible point has nonnegative first coordinate. -/
theorem first_nonneg_of_feasible {x : Fin 2 → ℝ}
    (hx : x ∈ problem.toMinimizationProblem.feasibleSet) :
    0 ≤ x 0 := by
  rcases (mem_feasibleSet_iff_bounds x).1 hx with
    ⟨hx2_nonneg, hx2_le⟩
  have hcube_nonneg : 0 ≤ x 0 ^ (3 : ℕ) := le_trans hx2_nonneg hx2_le
  by_contra hx0_neg
  have hx0_lt : x 0 < 0 := lt_of_not_ge hx0_neg
  have hcube_lt : x 0 ^ (3 : ℕ) < 0 := by
    rw [show (3 : ℕ) = 2 + 1 by rfl, pow_succ, pow_two]
    exact mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg hx0_lt hx0_lt) hx0_lt
  -- A negative first coordinate would force a negative cube, contradicting feasibility.
  exact hcube_lt.not_ge hcube_nonneg

/-- A vector is on the nonnegative horizontal ray exactly when its first coordinate is nonnegative
and its second coordinate vanishes. -/
theorem mem_horizontalRay_iff (d : Fin 2 → ℝ) :
    d ∈ nonnegativeHorizontalRayFinTwo ↔ 0 ≤ d 0 ∧ d 1 = 0 :=
  Iff.rfl

/-- The nonnegative horizontal ray consists of the vectors `(α, 0)` with `α ≥ 0`. -/
theorem horizontalRay_eq_setOf_exists :
    nonnegativeHorizontalRayFinTwo = {d | ∃ a : ℝ, 0 ≤ a ∧ d = Pi.single 0 a} := by
  apply Set.ext
  intro d
  rw [mem_horizontalRay_iff]
  change (0 ≤ d 0 ∧ d 1 = 0) ↔ ∃ a : ℝ, 0 ≤ a ∧ d = Pi.single 0 a
  constructor
  · rintro ⟨hd₀, hd₁⟩
    refine ⟨d 0, hd₀, ?_⟩
    -- The first coordinate determines the supported vector.
    funext i
    fin_cases i <;> simp [hd₁]
  · rintro ⟨a, ha, rfl⟩
    -- A vector supported at index zero vanishes at index one.
    exact ⟨by simpa [Pi.single_apply] using ha, by simp⟩

/-- A vector is on the horizontal axis exactly when its second coordinate vanishes. -/
theorem mem_horizontalAxis_iff (d : Fin 2 → ℝ) :
    d ∈ horizontalAxis ↔ d 1 = 0 := by
  constructor
  · rintro ⟨α, rfl⟩
    -- Axis vectors are supported only in the first coordinate.
    simp
  · intro hd1
    refine ⟨d 0, ?_⟩
    -- The first coordinate determines the whole vector once the second coordinate is zero.
    funext i
    fin_cases i <;> simp [hd1]

/-- The Euclidean objective is the first coordinate projection and has gradient `e₀` at the
origin. -/
private theorem hasGradientAt_objective :
    HasGradientAt problem.euclideanObjective
      (EuclideanSpace.single 0 (1 : ℝ)) euclideanSolution := by
  -- The transported objective is exactly the first coordinate projection.
  change HasGradientAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0)
    (EuclideanSpace.single 0 (1 : ℝ)) euclideanSolution
  exact EuclideanSpace.hasGradientAt_coordinate 0 euclideanSolution

/-- The Euclidean second inequality is the second coordinate projection and has gradient `e₁` at
the origin. -/
theorem hasGradientAt_constraint2 :
    HasGradientAt (problem.euclideanConstraint 1)
      (EuclideanSpace.single 1 (1 : ℝ)) euclideanSolution := by
  -- The second inequality is linear in the second coordinate.
  change HasGradientAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1)
    (EuclideanSpace.single 1 (1 : ℝ)) euclideanSolution
  exact EuclideanSpace.hasGradientAt_coordinate 1 euclideanSolution

/-- The cubic of the first coordinate has zero gradient at the origin. -/
private theorem hasGradientAt_coordinateCube :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 ^ (3 : ℕ)) 0 euclideanSolution := by
  have hcoord := (EuclideanSpace.hasGradientAt_coordinate 0 euclideanSolution).hasFDerivAt
  have hpow : HasDerivAt (fun z : ℝ ↦ z ^ (3 : ℕ)) 0 (euclideanSolution 0) := by
    -- The scalar cubic derivative equals `3 z²`, hence vanishes at `z = 0`.
    simpa [euclideanSolution, solution] using (hasDerivAt_pow 3 (euclideanSolution 0))
  -- Composing the scalar cubic derivative with the coordinate projection yields a zero derivative.
  rw [hasGradientAt_iff_hasFDerivAt]
  simpa [Function.comp_def] using hpow.comp_hasFDerivAt euclideanSolution hcoord

/-- The Euclidean first inequality has gradient `(0, -1)` at the origin. -/
theorem hasGradientAt_constraint1 :
    HasGradientAt (problem.euclideanConstraint 0)
      (EuclideanSpace.single 1 (-1 : ℝ)) euclideanSolution := by
  change HasGradientAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 ^ (3 : ℕ) - y 1)
    (EuclideanSpace.single 1 (-1 : ℝ)) euclideanSolution
  rw [hasGradientAt_iff_hasFDerivAt]
  change HasFDerivAt
    ((fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 ^ (3 : ℕ)) - fun y ↦ y 1)
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace.single 1 (-1 : ℝ)))
    euclideanSolution
  have hcube := hasGradientAt_coordinateCube.hasFDerivAt
  have hcoord1 := (EuclideanSpace.hasGradientAt_coordinate 1 euclideanSolution).hasFDerivAt
  have hneg_map :
      -(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace.single 1 (1 : ℝ))) =
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace.single 1 (-1 : ℝ)) := by
    apply ContinuousLinearMap.ext
    intro v
    simp [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left]
  -- The cubic term contributes zero derivative at the origin, while the linear term contributes
  -- the negative second coordinate functional.
  simpa [hneg_map] using hcube.sub hcoord1

/-- Both active inequalities are differentiable at the origin. -/
private theorem hasDifferentiableActiveConstraintsAt :
    problem.HasDifferentiableActiveConstraintsAt solution := by
  intro i hi
  fin_cases i
  · -- The first constraint is differentiable because its Euclidean transport has a gradient.
    exact
      (problem.differentiableAt_euclideanConstraint_iff 0 solution).1
        hasGradientAt_constraint1.differentiableAt
  · -- The second constraint is linear, so its Euclidean transport is differentiable everywhere.
    exact
      (problem.differentiableAt_euclideanConstraint_iff 1 solution).1
        hasGradientAt_constraint2.differentiableAt

/-- The first linearized constraint pairing at the origin is the negative second coordinate of the
direction. -/
private theorem linearizedPairing_constraint1 (d : Fin 2 → ℝ) :
    problem.linearizedConstraintPairing solution d 0 = -d 1 := by
  rw [problem.linearizedConstraintPairing_eq_euclideanConstraint
    solution d 0]
  change (fderiv ℝ (problem.euclideanConstraint 0) euclideanSolution)
      (WithLp.toLp 2 d) = -d 1
  rw [hasGradientAt_constraint1.hasFDerivAt.fderiv]
  -- Evaluating the derivative against `d` reads off the second coordinate with a minus sign.
  simp [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left]

/-- The second linearized constraint pairing at the origin is the second coordinate of the
direction. -/
private theorem linearizedPairing_constraint2 (d : Fin 2 → ℝ) :
    problem.linearizedConstraintPairing solution d 1 = d 1 := by
  rw [problem.linearizedConstraintPairing_eq_euclideanConstraint
    solution d 1]
  change (fderiv ℝ (problem.euclideanConstraint 1) euclideanSolution)
      (WithLp.toLp 2 d) = d 1
  rw [hasGradientAt_constraint2.hasFDerivAt.fderiv]
  -- The second constraint is the second coordinate projection itself.
  simp [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left]

/-- A direction is linearly feasible at the origin exactly when its second coordinate vanishes. -/
theorem mem_linearizedDirections_iff (d : Fin 2 → ℝ) :
    d ∈ problem.linearizedFeasibleDirectionSet solution ↔ d 1 = 0 := by
  rw [problem.mem_linearizedFeasibleDirectionSet_iff_explicit solution d]
  constructor
  · rintro ⟨_, _, _, hIneq⟩
    have hactive0 :
        (0 : Fin 2) ∈ problem.activeInequalityIndices solution := by
      apply (problem.mem_activeInequalityIndices_iff solution 0).2
      refine ⟨Set.mem_univ _, ?_⟩
      change constraint1 solution = 0
      simp [constraint1, solution]
    have hactive1 :
        (1 : Fin 2) ∈ problem.activeInequalityIndices solution := by
      apply (problem.mem_activeInequalityIndices_iff solution 1).2
      refine ⟨Set.mem_univ _, ?_⟩
      change constraint2 solution = 0
      simp [constraint2, solution]
    have hConstraint1_nonneg :
        0 ≤ problem.linearizedConstraintPairing solution d 0 :=
      hIneq 0 hactive0
    have hConstraint2_nonneg :
        0 ≤ problem.linearizedConstraintPairing solution d 1 :=
      hIneq 1 hactive1
    rw [linearizedPairing_constraint1] at hConstraint1_nonneg
    rw [linearizedPairing_constraint2] at hConstraint2_nonneg
    -- The two active-constraint inequalities force `d 1` to be both nonnegative and nonpositive.
    linarith
  · intro hd1
    refine ⟨(show solution ∈ problem.toMinimizationProblem.feasibleSet from by
        rw [mem_feasibleSet_iff_bounds]
        simp [solution]),
      hasDifferentiableActiveConstraintsAt, ?_, ?_⟩
    · -- There are no equality constraints in this problem.
      intro i hi
      exact (Set.notMem_empty i hi).elim
    · intro i hi
      fin_cases i
      · -- The first active inequality says `-d₂ ≥ 0`, which is automatic when `d₂ = 0`.
        change 0 ≤ problem.linearizedConstraintPairing solution d 0
        rw [linearizedPairing_constraint1]
        simp [hd1]
      · -- The second active inequality says `d₂ ≥ 0`, also automatic when `d₂ = 0`.
        change 0 ≤ problem.linearizedConstraintPairing solution d 1
        rw [linearizedPairing_constraint2]
        simp [hd1]

/-- Every positive tangent direction at the origin lies on the nonnegative horizontal ray. -/
private theorem mem_horizontalRay_of_mem_posTangentConeAt {d : Fin 2 → ℝ}
    (hd : d ∈ posTangentConeAt problem.toMinimizationProblem.feasibleSet solution) :
    d ∈ nonnegativeHorizontalRayFinTwo := by
  rcases (mem_posTangentConeAt_iff_exists_seq_pos).1 hd with
    ⟨dSeq, delta, hdelta_pos, hfeasible, hTendsto_dSeq, hTendsto_delta⟩
  rw [tendsto_pi_nhds] at hTendsto_dSeq
  have hTendsto_first :
      Filter.Tendsto (fun k ↦ dSeq k 0) Filter.atTop (nhds (d 0)) :=
    hTendsto_dSeq 0
  have hTendsto_second :
      Filter.Tendsto (fun k ↦ dSeq k 1) Filter.atTop (nhds (d 1)) :=
    hTendsto_dSeq 1
  have hsecond_nonneg : ∀ k, 0 ≤ dSeq k 1 := by
    intro k
    have hk_feasible :
        delta k • dSeq k ∈ problem.toMinimizationProblem.feasibleSet := by
      simpa [solution] using hfeasible k
    have hk_bounds :=
      (mem_feasibleSet_iff_bounds (delta k • dSeq k)).1
        hk_feasible
    have hk_scaled : 0 ≤ delta k * dSeq k 1 := by
      simpa [Pi.smul_apply] using hk_bounds.1
    exact nonneg_of_mul_nonneg_right hk_scaled (hdelta_pos k)
  have hfirst_nonneg : ∀ k, 0 ≤ dSeq k 0 := by
    intro k
    have hk_feasible :
        delta k • dSeq k ∈ problem.toMinimizationProblem.feasibleSet := by
      simpa [solution] using hfeasible k
    have hk_first_nonneg :
        0 ≤ (delta k • dSeq k) 0 :=
      first_nonneg_of_feasible hk_feasible
    have hk_scaled : 0 ≤ delta k * dSeq k 0 := by
      simpa [Pi.smul_apply] using hk_first_nonneg
    exact nonneg_of_mul_nonneg_right hk_scaled (hdelta_pos k)
  have hsecond_le_rhs : ∀ k, dSeq k 1 ≤ delta k ^ (2 : ℕ) * dSeq k 0 ^ (3 : ℕ) := by
    intro k
    have hk_feasible :
        delta k • dSeq k ∈ problem.toMinimizationProblem.feasibleSet := by
      simpa [solution] using hfeasible k
    have hk_bounds :=
      (mem_feasibleSet_iff_bounds (delta k • dSeq k)).1
        hk_feasible
    have hk_scaled :
        delta k * dSeq k 1 ≤ delta k * (delta k ^ (2 : ℕ) * dSeq k 0 ^ (3 : ℕ)) := by
      calc
        delta k * dSeq k 1 ≤ (delta k * dSeq k 0) ^ (3 : ℕ) := hk_bounds.2
        _ = delta k * (delta k ^ (2 : ℕ) * dSeq k 0 ^ (3 : ℕ)) := by ring
    exact (mul_le_mul_iff_right₀ (hdelta_pos k)).1 hk_scaled
  have hTendsto_rhs :
      Filter.Tendsto (fun k ↦ delta k ^ (2 : ℕ) * dSeq k 0 ^ (3 : ℕ))
        Filter.atTop (nhds (0 : ℝ)) := by
    have hdelta_sq :
        Filter.Tendsto (fun k ↦ delta k ^ (2 : ℕ)) Filter.atTop (nhds ((0 : ℝ) ^ (2 : ℕ))) :=
      hTendsto_delta.pow 2
    have hfirst_cube :
        Filter.Tendsto (fun k ↦ dSeq k 0 ^ (3 : ℕ)) Filter.atTop (nhds (d 0 ^ (3 : ℕ))) :=
      hTendsto_first.pow 3
    simpa using hdelta_sq.mul hfirst_cube
  have hd0_nonneg : 0 ≤ d 0 :=
    ge_of_tendsto' hTendsto_first hfirst_nonneg
  have hd1_nonneg : 0 ≤ d 1 :=
    ge_of_tendsto' hTendsto_second hsecond_nonneg
  have hd1_nonpos : d 1 ≤ 0 :=
    le_of_tendsto_of_tendsto' hTendsto_second hTendsto_rhs hsecond_le_rhs
  have hd1_zero : d 1 = 0 := le_antisymm hd1_nonpos hd1_nonneg
  -- The tangent-cone limit therefore lies on the nonnegative horizontal ray.
  exact (mem_horizontalRay_iff d).2 ⟨hd0_nonneg, hd1_zero⟩

/-- Every vector on the nonnegative horizontal ray is a positive tangent direction at the origin. -/
private theorem horizontalRay_subset_posTangentConeAt :
    nonnegativeHorizontalRayFinTwo ⊆
      posTangentConeAt problem.toMinimizationProblem.feasibleSet solution := by
  intro d hd
  rcases (mem_horizontalRay_iff d).1 hd with ⟨hd0_nonneg, hd1_zero⟩
  refine (mem_posTangentConeAt_iff_exists_seq_pos).2 ?_
  refine ⟨fun _ ↦ d, fun k ↦ 1 / ((k : ℝ) + 1), ?_, ?_, ?_, ?_⟩
  · -- The standard reciprocal sequence gives strictly positive step sizes.
    intro k
    positivity
  · intro k
    have hdelta_nonneg : 0 ≤ 1 / ((k : ℝ) + 1) := by positivity
    have hscaled_nonneg : 0 ≤ (1 / ((k : ℝ) + 1)) * d 0 :=
      mul_nonneg hdelta_nonneg hd0_nonneg
    have hcube_nonneg : 0 ≤ ((1 / ((k : ℝ) + 1)) * d 0) ^ (3 : ℕ) := by positivity
    -- The explicit feasible points lie on the feasible horizontal ray `(t α, 0)`.
    rw [mem_feasibleSet_iff_bounds]
    simpa [solution, Pi.smul_apply, hd1_zero] using hcube_nonneg
  · -- The direction sequence is constant and converges to `d`.
    exact tendsto_const_nhds
  · -- The reciprocal step sizes converge to zero.
    exact tendsto_one_div_add_atTop_nhds_zero_nat

/-- The origin is feasible and globally minimizes the first coordinate over the cubic region. -/
theorem isGlobalMinimizer :
    solution ∈ problem.toMinimizationProblem.feasibleSet ∧
      IsMinOn problem.objective problem.toMinimizationProblem.feasibleSet solution := by
  constructor
  · -- The origin satisfies both defining inequalities with equality.
    rw [mem_feasibleSet_iff_bounds]
    simp [solution]
  · rw [isMinOn_iff]
    intro x hx
    -- Feasibility gives the lower bound `0 = f(0)` for the objective.
    change 0 ≤ x 0
    exact first_nonneg_of_feasible hx

/-- The sequential feasible directions, given by the positive tangent cone at the origin, form the
nonnegative horizontal ray. -/
theorem posTangentConeAt_solution :
    posTangentConeAt problem.toMinimizationProblem.feasibleSet solution =
      nonnegativeHorizontalRayFinTwo := by
  ext d
  constructor
  · intro hd
    -- The forward inclusion extracts the sequential witnesses and squeezes the coordinates.
    exact mem_horizontalRay_of_mem_posTangentConeAt hd
  · intro hd
    -- The converse direction uses constant directions along the feasible ray.
    exact horizontalRay_subset_posTangentConeAt hd

/-- The linearized feasible directions at the origin form the entire horizontal axis. -/
theorem linearizedDirections_eq_horizontalAxis :
    problem.linearizedFeasibleDirectionSet solution =
      horizontalAxis := by
  ext d
  -- Both sides are exactly the condition that the second coordinate vanishes.
  rw [mem_linearizedDirections_iff,
    mem_horizontalAxis_iff]

/-- Abadie's constraint qualification fails at the origin. -/
theorem not_abadieCQAt_solution :
    ¬ problem.AbadieCQAt solution := by
  rw [problem.abadieCQAt_iff]
  intro hCQ
  let witness : Fin 2 → ℝ := Pi.single 0 (-1 : ℝ)
  have hw_linearized :
      witness ∈ problem.linearizedFeasibleDirectionSet solution := by
    rw [linearizedDirections_eq_horizontalAxis,
      mem_horizontalAxis_iff]
    -- The witness lies on the horizontal axis because its second coordinate is zero.
    simp [witness]
  have hw_tangent :
      witness ∈ posTangentConeAt problem.toMinimizationProblem.feasibleSet solution := by
    rw [hCQ]
    exact hw_linearized
  have hw_not_tangent :
      witness ∉ posTangentConeAt problem.toMinimizationProblem.feasibleSet solution := by
    rw [posTangentConeAt_solution,
      mem_horizontalRay_iff]
    -- The same witness is excluded from the tangent cone because its first coordinate is negative.
    simp [witness]
  exact hw_not_tangent hw_tangent

/-- The objective gradient at the origin is `(1, 0)`. -/
theorem gradient_objective :
    gradient problem.euclideanObjective euclideanSolution =
      EuclideanSpace.single 0 (1 : ℝ) := by
  -- The objective is the first coordinate projection in Euclidean coordinates.
  exact hasGradientAt_objective.gradient

/-- The gradient of the first inequality at the origin is `(0, -1)`. -/
theorem gradient_constraint1 :
    gradient (problem.euclideanConstraint 0) euclideanSolution =
      EuclideanSpace.single 1 (-1 : ℝ) := by
  -- The cubic term contributes no first-order part at the origin, leaving only `-x₂`.
  exact hasGradientAt_constraint1.gradient

/-- The gradient of the second inequality at the origin is `(0, 1)`. -/
theorem gradient_constraint2 :
    gradient (problem.euclideanConstraint 1) euclideanSolution =
      EuclideanSpace.single 1 (1 : ℝ) := by
  -- The second constraint is exactly the second coordinate projection.
  exact hasGradientAt_constraint2.gradient

/-- At the origin the objective gradient is outside the real span of the two constraint
gradients: no real `λ₁` and `λ₂` give `∇ f(0) = λ₁ ∇ c₁(0) + λ₂ ∇ c₂(0)`. -/
theorem no_multiplier_combination :
    ¬ ∃ lam1 lam2 : ℝ,
        gradient problem.euclideanObjective euclideanSolution =
          lam1 • gradient (problem.euclideanConstraint 0) euclideanSolution +
            lam2 •
              gradient (problem.euclideanConstraint 1) euclideanSolution := by
  rintro ⟨lam1, lam2, hGradientEq⟩
  rw [gradient_objective,
    gradient_constraint1,
    gradient_constraint2] at hGradientEq
  have hCoord0 : (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) 0 =
      (lam1 • EuclideanSpace.single 1 (-1 : ℝ) +
        lam2 • EuclideanSpace.single 1 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) 0 :=
    congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hGradientEq
  -- Reading the zeroth coordinate gives the contradiction `1 = 0`.
  simp at hCoord0

end ReasLib.Optimization.CubicCusp
