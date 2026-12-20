/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Basic.Real.Basic
public import ReasLib.Optimization.Problems.Basic
public import ReasLib.Optimization.Problems.Algorithm
public import ReasLib.Analysis.Polynomial.BoundedByNat

/-!
# Computational optimization and approximation

An optimization problem assigns real objective values to feasible solutions of
encoded instances and specifies minimization or maximization. Optimality is
comparison with every feasible solution at factor one. An approximation
algorithm has polynomial runtime in the input encoding size and meets the
multiplicative comparison with every feasible solution.
-/

@[expose] public section

universe u v

/-- An optimization problem may seek either the greatest or the least attainable objective value. -/
inductive OptimizationSense where
  | max
  | min

/-- An optimization problem packages instances, feasible solutions, encoding-size data, an objective-value function, and a choice of optimization direction. -/
structure OptimizationProblem where
  Instance : Type u
  encodingSize : Instance → Nat
  Solution : Instance → Type v
  solutionEncodingSize : (i : Instance) → Solution i → Nat
  solutionExists : ∀ i : Instance, Nonempty (Solution i)
  objectiveValue : (i : Instance) → Solution i → ℝ
  goal : OptimizationSense

namespace OptimizationProblem

/-- Build an optimization problem from its explicit instance and solution families and associated data. -/
def ofData (Instance : Type u) (encodingSize : Instance → Nat)
    (Solution : Instance → Type v)
    (solutionEncodingSize : (i : Instance) → Solution i → Nat)
    (solutionExists : ∀ i : Instance, Nonempty (Solution i))
    (objectiveValue : (i : Instance) → Solution i → ℝ)
    (goal : OptimizationSense) : OptimizationProblem where
  Instance := Instance
  encodingSize := encodingSize
  Solution := Solution
  solutionEncodingSize := solutionEncodingSize
  solutionExists := solutionExists
  objectiveValue := objectiveValue
  goal := goal

/-- Forgetting objective data yields the underlying problem with the same instance and solution families. -/
def toProblem (P : OptimizationProblem) : Problem :=
  Problem.ofAnswerFamily P.Instance P.Solution

/-- The answer-family view of a problem built by `ofData`. -/
theorem ofData_toProblem (Instance : Type u) (encodingSize : Instance → Nat)
    (Solution : Instance → Type v)
    (solutionEncodingSize : (i : Instance) → Solution i → Nat)
    (solutionExists : ∀ i : Instance, Nonempty (Solution i))
    (objectiveValue : (i : Instance) → Solution i → ℝ)
    (goal : OptimizationSense) :
    (ofData Instance encodingSize Solution solutionEncodingSize solutionExists objectiveValue goal).toProblem =
      Problem.ofAnswerFamily Instance Solution := by rfl

/-- Expanding `toProblem` gives the answer-family problem of feasible solutions. -/
theorem toProblem_def (P : OptimizationProblem) :
    P.toProblem = Problem.ofAnswerFamily P.Instance P.Solution := by rfl

/-- Multiplicative comparison of a feasible solution with another solution according to the optimization sense. -/
def withinFactor (P : OptimizationProblem) (α : ℝ) (i : P.Instance)
    (s s' : P.Solution i) : Prop :=
  match P.goal with
  | OptimizationSense.max => P.objectiveValue i s' ≤ α * P.objectiveValue i s
  | OptimizationSense.min => P.objectiveValue i s ≤ α * P.objectiveValue i s'

/-- Computation rule for `withinFactor` in the maximization case. -/
theorem withinFactor_max_iff (P : OptimizationProblem) (α : ℝ) (i : P.Instance)
    (s s' : P.Solution i) (hgoal : P.goal = OptimizationSense.max) :
    P.withinFactor α i s s' ↔ P.objectiveValue i s' ≤ α * P.objectiveValue i s := by
  simp [OptimizationProblem.withinFactor, hgoal]

/-- Computation rule for `withinFactor` in the minimization case. -/
theorem withinFactor_min_iff (P : OptimizationProblem) (α : ℝ) (i : P.Instance)
    (s s' : P.Solution i) (hgoal : P.goal = OptimizationSense.min) :
    P.withinFactor α i s s' ↔ P.objectiveValue i s ≤ α * P.objectiveValue i s' := by
  simp [OptimizationProblem.withinFactor, hgoal]

/-- A solution is optimal when it is within factor one of every feasible comparison solution. -/
def IsOptimalSolution (P : OptimizationProblem) (i : P.Instance) (s : P.Solution i) : Prop :=
  ∀ s' : P.Solution i, P.withinFactor 1 i s s'

/-- Factor-one maximization comparison reduces to objective-value domination. -/
theorem withinFactor_one_max_iff (P : OptimizationProblem) (i : P.Instance)
    (s s' : P.Solution i) (hgoal : P.goal = OptimizationSense.max) :
    P.withinFactor 1 i s s' ↔ P.objectiveValue i s' ≤ P.objectiveValue i s := by
  simpa only [one_mul] using (OptimizationProblem.withinFactor_max_iff P 1 i s s' hgoal)

/-- In a maximization problem, optimality is objective-value domination over all feasible solutions. -/
theorem isOptimalSolution_max_iff (P : OptimizationProblem) (i : P.Instance)
    (s : P.Solution i) (hgoal : P.goal = OptimizationSense.max) :
    P.IsOptimalSolution i s ↔ ∀ s' : P.Solution i, P.objectiveValue i s' ≤ P.objectiveValue i s := by
  constructor
  · intro hs s'
    exact (P.withinFactor_one_max_iff i s s' hgoal).mp (hs s')
  · intro hs s'
    exact (P.withinFactor_one_max_iff i s s' hgoal).mpr (hs s')

/-- In a minimization problem, optimality is objective-value domination over all feasible solutions. -/
theorem isOptimalSolution_min_iff (P : OptimizationProblem) (i : P.Instance)
    (s : P.Solution i) (hgoal : P.goal = OptimizationSense.min) :
    P.IsOptimalSolution i s ↔ ∀ s' : P.Solution i, P.objectiveValue i s ≤ P.objectiveValue i s' := by
  simp [OptimizationProblem.IsOptimalSolution, OptimizationProblem.withinFactor, hgoal]

/-- A multiplicative approximation algorithm has polynomial runtime and compares its output with every feasible solution. -/
structure IsApproximationAlgorithm (P : OptimizationProblem) (α : ℝ)
    (A : Problem.Algorithm P.toProblem) : Prop where
  one_le_alpha : 1 ≤ α
  runtime_polynomial : Function.PolynomiallyBoundedByNat A.runTime P.encodingSize
  approximation_bound : ∀ i : P.Instance, ∀ s' : P.Solution i,
    P.withinFactor α i (A.solve i) s'

namespace IsApproximationAlgorithm

variable {P : OptimizationProblem} {α : ℝ} {A : Problem.Algorithm P.toProblem}

/-- Construct an approximation-algorithm contract from its defining clauses. -/
def ofClauses (one_le_alpha : 1 ≤ α)
    (runtime_polynomial : Function.PolynomiallyBoundedByNat A.runTime P.encodingSize)
    (approximation_bound : ∀ i : P.Instance, ∀ s' : P.Solution i,
      P.withinFactor α i (A.solve i) s') : P.IsApproximationAlgorithm α A where
  one_le_alpha := one_le_alpha
  runtime_polynomial := runtime_polynomial
  approximation_bound := approximation_bound

end IsApproximationAlgorithm
end OptimizationProblem
end
