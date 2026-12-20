/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.MeasurableSpace.Prod
public import Mathlib.Probability.HasLaw
public import ReasLib.Probability.Process.Euclidean

/-!
# Pathwise strong solutions of stochastic differential equations

A strong-solution operator assigns a continuous solution path to an initial
state and a continuous driving path. At each horizon it is measurable from the
initial state and driver history to the solution history. For a prescribed
initial law, the uniqueness condition asks for a single operator that solves
the equation on every admissible Brownian input and agrees pathwise with every
solution on the same input.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 26.
-/

@[expose] public section

open MeasureTheory

universe u

namespace ProbabilityTheory

/-- A pathwise strong-solution operator sends an initial state and a continuous driving path to a
continuous solution path. At each horizon the map is jointly measurable from the product of the
initial-state Borel σ-algebra and the driver history to the solution history. -/
structure StrongSolutionOperator (n m : ℕ) where
  /-- The solution path assigned to an initial state and driving path. -/
  toFun (x : Fin n → ℝ) (w : EuclideanPathSpace m) : EuclideanPathSpace n
  /-- Joint measurability up to time `t` with respect to the driver and solution histories. -/
  measurable_up_to (t : NNReal) :
    Measurable[
      MeasurableSpace.prod inferInstance (EuclideanPathSpace.prefixMeasurableSpace m t),
      EuclideanPathSpace.prefixMeasurableSpace n t]
      fun xw : (Fin n → ℝ) × EuclideanPathSpace m ↦ toFun xw.1 xw.2

/-- Realizing a strong-solution operator on random initial states and continuous driving paths
gives the corresponding continuous state-path random variable. -/
abbrev StrongSolutionOperator.realization {n m : ℕ} (F : StrongSolutionOperator n m)
    {Ω : Type u} (ξ : Ω → Fin n → ℝ) (W : Ω → EuclideanPathSpace m) :
    Ω → EuclideanPathSpace n :=
  fun ω ↦ F.toFun (ξ ω) (W ω)

/-- A continuous path-valued process `X` is a strong solution relative to `SolvesSDE` if a
pathwise strong-solution operator realizes it from the initial state `ξ` and driver `W`, and
the realized process satisfies `SolvesSDE ξ W X`. The operator is measurable at every horizon
from the initial-state Borel σ-algebra and driver history to the solution history. -/
def StrongSolution {Ω : Type u} [MeasurableSpace Ω] (n m : ℕ)
    (SolvesSDE : (Ω → Fin n → ℝ) → (Ω → EuclideanPathSpace m) →
      (Ω → EuclideanPathSpace n) → Prop)
    (ξ : Ω → Fin n → ℝ) (W : Ω → EuclideanPathSpace m) (X : Ω → EuclideanPathSpace n) : Prop :=
  ∃ F : StrongSolutionOperator n m,
    X = F.realization ξ W ∧ SolvesSDE ξ W X

/-- A process is a strong solution exactly when there is a pathwise operator whose realization
from `ξ` and `W` is `X` and `X` satisfies the ambient SDE relation. The operator already
carries the measurability law for each time horizon. -/
theorem strongSolution_iff_exists_solver
    {Ω : Type u} [MeasurableSpace Ω] {n m : ℕ}
    {SolvesSDE : (Ω → Fin n → ℝ) → (Ω → EuclideanPathSpace m) →
      (Ω → EuclideanPathSpace n) → Prop}
    {ξ : Ω → Fin n → ℝ} {W : Ω → EuclideanPathSpace m} {X : Ω → EuclideanPathSpace n} :
    StrongSolution n m SolvesSDE ξ W X ↔
      ∃ F : StrongSolutionOperator n m,
        (X = fun ω ↦ F.toFun (ξ ω) (W ω)) ∧ SolvesSDE ξ W X :=
  Iff.rfl

section

variable {n m : ℕ}

variable
    (IsBrownianMotion : {Ω : Type u} → [MeasurableSpace Ω] → Measure Ω →
      Filtration NNReal (inferInstance : MeasurableSpace Ω) → (Ω → EuclideanPathSpace m) → Prop)
    (IsSolution : {Ω : Type u} → [MeasurableSpace Ω] → Measure Ω →
      Filtration NNReal (inferInstance : MeasurableSpace Ω) → (Ω → Fin n → ℝ) →
        (Ω → EuclideanPathSpace m) → (Ω → EuclideanPathSpace n) → Prop)

/-- A strong-solution operator `F` realizes a unique strong solution for the initial law `μ`
if it solves the SDE on every Brownian input whose initial state is measurable at time zero,
independent of the driver, and has law `μ`. Every competing solution on the same input equals
the realization of `F` as a continuous path-valued function. -/
def StrongSolutionOperator.IsUniqueStrongSolution
    (F : StrongSolutionOperator n m) (μ : Measure (Fin n → ℝ)) : Prop :=
  (∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
      (ℱ : Filtration NNReal (inferInstance : MeasurableSpace Ω))
      (ξ : Ω → Fin n → ℝ) (W : Ω → EuclideanPathSpace m),
      IsBrownianMotion P ℱ W →
      Measurable[ℱ 0] ξ →
      IndepFun ξ W P →
      HasLaw ξ μ P →
      IsSolution P ℱ ξ W (F.realization ξ W)) ∧
    ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
      (ℱ : Filtration NNReal (inferInstance : MeasurableSpace Ω))
      (ξ : Ω → Fin n → ℝ) (W : Ω → EuclideanPathSpace m) (X : Ω → EuclideanPathSpace n),
      IsBrownianMotion P ℱ W →
      Measurable[ℱ 0] ξ →
      IndepFun ξ W P →
      HasLaw ξ μ P →
      IsSolution P ℱ ξ W X →
      X = F.realization ξ W

/-- The SDE has a unique strong solution for initial law `μ` if a single strong-solution
operator solves it on every admissible Brownian input with that initial law and every competing
solution on the same input equals the operator's realization as a continuous path-valued function. -/
def HasUniqueStrongSolution (μ : Measure (Fin n → ℝ)) : Prop :=
  ∃ F : StrongSolutionOperator n m,
    StrongSolutionOperator.IsUniqueStrongSolution IsBrownianMotion IsSolution F μ

variable {IsBrownianMotion IsSolution}

/-- An operator realizing a unique strong solution solves the SDE on every Brownian input
whose initial state is measurable at time zero, independent of the driver, and has law `μ`. -/
theorem StrongSolutionOperator.IsUniqueStrongSolution.solves_all_inputs
    {F : StrongSolutionOperator n m} {μ : Measure (Fin n → ℝ)}
    (hF : StrongSolutionOperator.IsUniqueStrongSolution IsBrownianMotion IsSolution F μ)
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
    (ℱ : Filtration NNReal (inferInstance : MeasurableSpace Ω))
    (ξ : Ω → Fin n → ℝ) (W : Ω → EuclideanPathSpace m) :
    IsBrownianMotion P ℱ W →
    Measurable[ℱ 0] ξ →
    IndepFun ξ W P →
    HasLaw ξ μ P →
    IsSolution P ℱ ξ W (F.realization ξ W) :=
  hF.1 P ℱ ξ W

/-- On the same admissible Brownian input with initial law `μ`, every solution equals the
unique strong-solution operator's realization as a continuous path-valued function. -/
theorem StrongSolutionOperator.IsUniqueStrongSolution.pathwise_unique
    {F : StrongSolutionOperator n m} {μ : Measure (Fin n → ℝ)}
    (hF : StrongSolutionOperator.IsUniqueStrongSolution IsBrownianMotion IsSolution F μ)
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
    (ℱ : Filtration NNReal (inferInstance : MeasurableSpace Ω))
    (ξ : Ω → Fin n → ℝ) (W : Ω → EuclideanPathSpace m) (X : Ω → EuclideanPathSpace n) :
    IsBrownianMotion P ℱ W →
    Measurable[ℱ 0] ξ →
    IndepFun ξ W P →
    HasLaw ξ μ P →
    IsSolution P ℱ ξ W X →
    X = F.realization ξ W :=
  hF.2 P ℱ ξ W X

end

end ProbabilityTheory

end
