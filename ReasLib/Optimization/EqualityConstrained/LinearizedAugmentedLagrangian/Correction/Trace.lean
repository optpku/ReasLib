/-
Project repository: https://github.com/optpku/ReasLib
-/

module

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.CorrectionRun
public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.CorrectionStochasticRun
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Interval.Finset.Nat

/-!
# Evaluation and solve counts for corrected LALM

The deterministic trace records the exact gradient, base-model step, and
correction at each transition. The length of a prefix gives the number of
gradient evaluations, primal solves, and correction solves.

For a stochastic prefix, each SPIDER refresh uses the refresh batch size in
gradient evaluations, and each recursive update uses twice the inner batch
size. Each transition counts two constraint evaluations, two Jacobian
evaluations, one primal solve, and one correction solve.
-/

public section

open MeasureTheory
open scoped BigOperators

namespace LALM.Correction

universe u v

variable {n m : ℕ}
variable {f : EuclideanSpace ℝ (Fin n) → ℝ}
variable {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
variable {x₀ : EuclideanSpace ℝ (Fin n)}
variable {multiplier₀ : EuclideanSpace ℝ (Fin m)}

namespace Run

variable {h : EqualityConstrained.Regularity f c}
variable {params : Parameters h x₀ multiplier₀}

/-- The deterministic corrected operational trace records the exact gradient,
base-model solve, and correction solve at each transition. -/
@[expose] noncomputable def exactGradientSolveTrace
    (run : Run f c params.rho params.beta x₀ multiplier₀) (K : ℕ) :
    List (EuclideanSpace ℝ (Fin n) ×
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) :=
  (List.range K).map (fun k ↦
    (gradient f (run.point k), run.baseStep k, run.correction k))

/-- The corrected deterministic trace has one explicit triple per transition. -/
theorem exactGradientSolveTrace_def
    (run : Run f c params.rho params.beta x₀ multiplier₀) (K : ℕ) :
    run.exactGradientSolveTrace K = (List.range K).map (fun k ↦
      (gradient f (run.point k), run.baseStep k, run.correction k)) := by
  -- Expose the one-entry-per-transition trace.
  rfl

/-- The number of transitions in a corrected deterministic prefix. -/
@[expose] noncomputable def iterationCount
    (run : Run f c params.rho params.beta x₀ multiplier₀) (K : ℕ) : ℕ :=
  (run.exactGradientSolveTrace K).length

/-- The number of exact first-order evaluations in a corrected deterministic prefix. -/
@[expose] noncomputable def firstOrderEvaluationCount
    (run : Run f c params.rho params.beta x₀ multiplier₀) (K : ℕ) : ℕ :=
  (run.exactGradientSolveTrace K).length

/-- The number of primal model linear-system solves in a corrected deterministic prefix. -/
@[expose] noncomputable def primalSolveCount
    (run : Run f c params.rho params.beta x₀ multiplier₀) (K : ℕ) : ℕ :=
  (run.exactGradientSolveTrace K).length

/-- The number of correction linear-system solves in a corrected deterministic prefix. -/
@[expose] noncomputable def correctionSolveCount
    (run : Run f c params.rho params.beta x₀ multiplier₀) (K : ℕ) : ℕ :=
  (run.exactGradientSolveTrace K).length

/-- Every corrected deterministic transition contributes one iteration count. -/
theorem iterationCount_spec
    (run : Run f c params.rho params.beta x₀ multiplier₀) (K : ℕ) :
    run.iterationCount K = K := by
  -- Mapping the range preserves its length.
  simp [iterationCount, exactGradientSolveTrace]

/-- Every corrected deterministic transition contributes one first-order evaluation. -/
theorem firstOrderEvaluationCount_spec
    (run : Run f c params.rho params.beta x₀ multiplier₀) (K : ℕ) :
    run.firstOrderEvaluationCount K = K := by
  -- Every trace entry contains exactly one exact gradient evaluation.
  simp [firstOrderEvaluationCount, exactGradientSolveTrace]

/-- Every corrected deterministic transition contributes one primal solve. -/
theorem primalSolveCount_spec
    (run : Run f c params.rho params.beta x₀ multiplier₀) (K : ℕ) :
    run.primalSolveCount K = K := by
  -- Every trace entry contains exactly one base-model solve.
  simp [primalSolveCount, exactGradientSolveTrace]

/-- Every corrected deterministic transition contributes one correction solve. -/
theorem correctionSolveCount_spec
    (run : Run f c params.rho params.beta x₀ multiplier₀) (K : ℕ) :
    run.correctionSolveCount K = K := by
  -- Every trace entry contains exactly one correction solve.
  simp [correctionSolveCount, exactGradientSolveTrace]

end Run

namespace StochasticRun

variable {Ξ : Type u} [MeasurableSpace Ξ] {ν : Measure Ξ} [IsProbabilityMeasure ν]
variable {Ω : Type v} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {h : EqualityConstrained.Regularity f c}
variable {oracle : EqualityConstrained.StochasticOracle f h.region ν}
variable {params : Parameters h x₀ multiplier₀} {Q B b : ℕ+}

/-- The concrete SPIDER gradient-evaluation count for a corrected stochastic prefix. -/
@[expose] noncomputable def gradientEvaluationCount
    (run : StochasticRun h oracle P x₀ multiplier₀ params Q B b) (K : ℕ) : ℕ :=
  ((List.range K).flatMap (fun k ↦
    if k % (Q : ℕ) = 0 then
      (List.range B).map (fun i ↦ run.sample k i)
    else
      (List.range b).map (fun i ↦ run.sample k i) ++
        (List.range b).map (fun i ↦ run.sample k i))).length

/-- The deterministic constraint-evaluation count of a corrected stochastic prefix,
including the base and SOC evaluations in every transition. -/
@[expose] noncomputable def constraintEvaluationCount
    (run : StochasticRun h oracle P x₀ multiplier₀ params Q B b) (K : ℕ) : ℕ :=
  2 * ((List.range K).map (fun k ↦ fun ω ↦ c (run.point (k + 1) ω))).length

/-- The deterministic Jacobian-evaluation count of a corrected stochastic prefix,
including the base and SOC evaluations in every transition. -/
@[expose] noncomputable def jacobianEvaluationCount
    (run : StochasticRun h oracle P x₀ multiplier₀ params Q B b) (K : ℕ) : ℕ :=
  2 * ((List.range K).map (fun k ↦ fun ω ↦ fderiv ℝ c (run.point k ω))).length

/-- The primal model solve count of a corrected stochastic prefix. -/
@[expose] noncomputable def primalSolveCount
    (run : StochasticRun h oracle P x₀ multiplier₀ params Q B b) (K : ℕ) : ℕ :=
  ((List.range K).map (fun k ↦ run.baseStep k)).length

/-- The correction solve count of a corrected stochastic prefix. -/
@[expose] noncomputable def correctionSolveCount
    (run : StochasticRun h oracle P x₀ multiplier₀ params Q B b) (K : ℕ) : ℕ :=
  ((List.range K).map (fun k ↦ run.correction k)).length

/-- The corrected SPIDER gradient counter has its refresh/update sum formula. -/
theorem gradientEvaluationCount_spec
    (run : StochasticRun h oracle P x₀ multiplier₀ params Q B b) (K : ℕ) :
    run.gradientEvaluationCount K = ∑ k ∈ Finset.range K,
      if k % (Q : ℕ) = 0 then (B : ℕ) else 2 * (b : ℕ) := by
  -- Convert the flattened batch lists into their finite sum of lengths.
  unfold gradientEvaluationCount
  rw [List.length_flatMap]
  rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  apply Finset.sum_congr rfl
  intro k hk
  split
  · simp
  · simp [two_mul]

/-- The corrected stochastic constraint counter is two per transition. -/
theorem constraintEvaluationCount_spec
    (run : StochasticRun h oracle P x₀ multiplier₀ params Q B b) (K : ℕ) :
    run.constraintEvaluationCount K = 2 * K := by
  -- Mapping the transition range preserves its length before the SOC factor.
  simp [constraintEvaluationCount]

/-- The corrected stochastic Jacobian counter is two per transition. -/
theorem jacobianEvaluationCount_spec
    (run : StochasticRun h oracle P x₀ multiplier₀ params Q B b) (K : ℕ) :
    run.jacobianEvaluationCount K = 2 * K := by
  -- Mapping the transition range preserves its length before the SOC factor.
  simp [jacobianEvaluationCount]

/-- The corrected stochastic primal-solve counter is one per transition. -/
theorem primalSolveCount_spec
    (run : StochasticRun h oracle P x₀ multiplier₀ params Q B b) (K : ℕ) :
    run.primalSolveCount K = K := by
  -- Mapping the transition range preserves its length.
  simp [primalSolveCount]

/-- The corrected stochastic correction-solve counter is one per transition. -/
theorem correctionSolveCount_spec
    (run : StochasticRun h oracle P x₀ multiplier₀ params Q B b) (K : ℕ) :
    run.correctionSolveCount K = K := by
  -- Mapping the transition range preserves its length.
  simp [correctionSolveCount]

end StochasticRun

end LALM.Correction

end
