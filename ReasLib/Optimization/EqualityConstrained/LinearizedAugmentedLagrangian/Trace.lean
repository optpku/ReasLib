/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.Run

/-!
# Operational traces of deterministic LALM

The trace records the exact objective gradient and the certified solution of the
Jacobian-induced linear system at each transition. A prefix of length `K` uses
`K` objective-gradient evaluations, Jacobian evaluations, and linear solves. It
uses `K + 1` constraint evaluations, including the initial constraint value.
-/

public section

namespace LALM

variable {n m : ℕ}
variable {f : EuclideanSpace ℝ (Fin n) → ℝ}
variable {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
variable {ρ β : ℝ}
variable {x₀ : EuclideanSpace ℝ (Fin n)}
variable {multiplier₀ : EuclideanSpace ℝ (Fin m)}

namespace Run

/-- The operational trace of a deterministic prefix: at transition `k`, the first
component is the exact objective-gradient oracle result and the second is the
stored solution of the Jacobian-induced linear system. -/
@[expose] noncomputable def exactGradientSolveTrace
    (run : Run f c ρ β x₀ multiplier₀) (K : ℕ) :
    List (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
  (List.range K).map (fun k ↦ (gradient f (run.point k), run.step k))

/-- The deterministic operational trace is indexed by exactly the first `K`
transitions of the run. -/
theorem exactGradientSolveTrace_def
    (run : Run f c ρ β x₀ multiplier₀) (K : ℕ) :
    run.exactGradientSolveTrace K =
      (List.range K).map (fun k ↦ (gradient f (run.point k), run.step k)) := rfl

/-- Every trace entry records the exact gradient used at that transition and a
step satisfying the corresponding Jacobian-induced first-order linear system. -/
theorem exactGradientSolveTrace_spec
    (run : Run f c ρ β x₀ multiplier₀) (K k : ℕ) (hk : k < K) :
    (gradient f (run.point k), run.step k) ∈
        run.exactGradientSolveTrace K ∧
      β • run.step k + ρ •
          EqualityConstrained.constraintGradient c (run.point k)
            (fderiv ℝ c (run.point k) (run.step k)) =
        -gradient f (run.point k) -
          EqualityConstrained.constraintGradient c (run.point k)
            (run.multiplier k + ρ • c (run.point k)) := by
  refine ⟨?_, run.optimality k⟩
  simp only [exactGradientSolveTrace, List.mem_map, List.mem_range]
  exact ⟨k, hk, rfl⟩

/-- The number of deterministic NR-LALM transitions in a traced prefix. -/
@[expose] noncomputable def iterationCount
    (run : Run f c ρ β x₀ multiplier₀) (K : ℕ) : ℕ :=
  (run.exactGradientSolveTrace K).length

/-- The trace contains exactly one deterministic NR-LALM transition per index below `K`. -/
theorem iterationCount_spec
    (run : Run f c ρ β x₀ multiplier₀) (K : ℕ) :
    run.iterationCount K = K := by
  simp [iterationCount, exactGradientSolveTrace]

/-- The number of exact first-order oracle evaluations in a deterministic prefix. -/
@[expose] noncomputable def firstOrderOracleEvaluationCount
    (run : Run f c ρ β x₀ multiplier₀) (K : ℕ) : ℕ :=
  (run.exactGradientSolveTrace K).length

/-- Exact-gradient LALM performs exactly one first-order oracle evaluation per transition. -/
theorem firstOrderOracleEvaluationCount_spec
    (run : Run f c ρ β x₀ multiplier₀) (K : ℕ) :
    run.firstOrderOracleEvaluationCount K = K := by
  simp [firstOrderOracleEvaluationCount, exactGradientSolveTrace]

/-- The objective-gradient evaluations used by a deterministic
prefix, one at the current point of every transition. -/
@[expose] noncomputable def objectiveGradientEvaluationCount
    (run : Run f c ρ β x₀ multiplier₀) (K : ℕ) : ℕ :=
  ((List.range K).map (fun k ↦ gradient f (run.point k))).length

/-- Deterministic NR-LALM evaluates the objective gradient once
per transition. -/
theorem objectiveGradientEvaluationCount_spec
    (run : Run f c ρ β x₀ multiplier₀) (K : ℕ) :
    run.objectiveGradientEvaluationCount K = K := by
  simp [objectiveGradientEvaluationCount]

/-- The constraint-residual evaluations consist of the one-time
initial value and the new residual produced by every transition. -/
@[expose] noncomputable def constraintEvaluationCount
    (run : Run f c ρ β x₀ multiplier₀) (K : ℕ) : ℕ :=
  ((List.range (K + 1)).map (fun k ↦ c (run.point k))).length

/-- A length-`K` deterministic prefix uses `K + 1` constraint
evaluations when the one-time value `c x₀` is included. -/
theorem constraintEvaluationCount_spec
    (run : Run f c ρ β x₀ multiplier₀) (K : ℕ) :
    run.constraintEvaluationCount K = K + 1 := by
  simp [constraintEvaluationCount]

/-- The constraint-Jacobian evaluations used at the current
point of every deterministic transition. -/
@[expose] noncomputable def jacobianEvaluationCount
    (run : Run f c ρ β x₀ multiplier₀) (K : ℕ) : ℕ :=
  ((List.range K).map (fun k ↦ fderiv ℝ c (run.point k))).length

/-- Deterministic NR-LALM evaluates one constraint Jacobian per
transition. -/
theorem jacobianEvaluationCount_spec
    (run : Run f c ρ β x₀ multiplier₀) (K : ℕ) :
    run.jacobianEvaluationCount K = K := by
  simp [jacobianEvaluationCount]

/-- The number of exact Jacobian-induced linear-system solves in a deterministic prefix. -/
@[expose] noncomputable def jacobianLinearSystemSolveCount
    (run : Run f c ρ β x₀ multiplier₀) (K : ℕ) : ℕ :=
  (run.exactGradientSolveTrace K).length

/-- Exact-gradient LALM performs exactly one certified Jacobian-induced solve per transition. -/
theorem jacobianLinearSystemSolveCount_spec
    (run : Run f c ρ β x₀ multiplier₀) (K : ℕ) :
    run.jacobianLinearSystemSolveCount K = K := by
  simp [jacobianLinearSystemSolveCount, exactGradientSolveTrace]

end Run

end LALM

end
