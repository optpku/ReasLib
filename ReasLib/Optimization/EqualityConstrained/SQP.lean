/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Equality-constrained SQP subproblems

A sequential quadratic programming subproblem minimizes a quadratic model in
the step direction subject to the linearized equality constraints. The model
uses a gradient vector and a continuous linear operator for the quadratic
term, and feasibility is expressed by the adjoint of the constraint-gradient
operator.

The module also expresses the assumption that steps along a sequence
eventually solve the subproblems built from the active constraint data.
-/

public section

noncomputable section

section Objective

variable {Point : Type*}
variable [NormedAddCommGroup Point] [InnerProductSpace ℝ Point]

/-- The quadratic SQP subproblem objective
`d ↦ gᵀ d + (1 / 2) dᵀ B d`. -/
@[expose] def sqpSubproblemObjective
    (g : Point) (B : Point →L[ℝ] Point) (d : Point) : ℝ :=
  inner ℝ g d + (1 / 2 : ℝ) * inner ℝ d (B d)

/-- The SQP quadratic objective at `d` is the sum of the linear term and half the quadratic term. -/
theorem sqpSubproblemObjective_apply
    (g : Point) (B : Point →L[ℝ] Point) (d : Point) :
    sqpSubproblemObjective g B d =
      inner ℝ g d + (1 / 2 : ℝ) * inner ℝ d (B d) :=
  rfl

end Objective

section Constraints

variable {Point Multiplier : Type*}
variable [NormedAddCommGroup Point] [InnerProductSpace ℝ Point] [CompleteSpace Point]
variable [NormedAddCommGroup Multiplier] [InnerProductSpace ℝ Multiplier]
  [CompleteSpace Multiplier]

/-- A direction `d` satisfies the linearized equality constraints when the Hilbert-space
adjoint of `A` sends `d` to `-cHat`. -/
@[expose] def satisfiesSqpLinearizedConstraints
    (A : Multiplier →L[ℝ] Point) (cHat : Multiplier) (d : Point) : Prop :=
  A.adjoint d = -cHat

/-- Linearized equality feasibility is equivalent to the adjoint equation `A.adjoint d = -cHat`. -/
theorem satisfiesSqpLinearizedConstraints_iff
    (A : Multiplier →L[ℝ] Point) (cHat : Multiplier) (d : Point) :
    satisfiesSqpLinearizedConstraints A cHat d ↔ A.adjoint d = -cHat :=
  Iff.rfl

/-- A step `d` solves the equality-constrained SQP quadratic subproblem when it satisfies the
linearized constraints and minimizes the quadratic model over all linearly feasible directions. -/
@[expose] def isSqpSubproblemSolution
    (g : Point) (B : Point →L[ℝ] Point)
    (A : Multiplier →L[ℝ] Point) (cHat : Multiplier) (d : Point) : Prop :=
  satisfiesSqpLinearizedConstraints A cHat d ∧
    ∀ d' : Point, satisfiesSqpLinearizedConstraints A cHat d' →
      sqpSubproblemObjective g B d ≤ sqpSubproblemObjective g B d'

/-- Unfolding `isSqpSubproblemSolution g B A cHat d` gives the feasibility and minimality
clauses of the SQP subproblem. -/
theorem isSqpSubproblemSolution_iff
    (g : Point) (B : Point →L[ℝ] Point)
    (A : Multiplier →L[ℝ] Point) (cHat : Multiplier) (d : Point) :
    isSqpSubproblemSolution g B A cHat d ↔
      satisfiesSqpLinearizedConstraints A cHat d ∧
        ∀ d' : Point, satisfiesSqpLinearizedConstraints A cHat d' →
          sqpSubproblemObjective g B d ≤ sqpSubproblemObjective g B d' :=
  Iff.rfl

/-- A solution of the SQP subproblem satisfies the linearized equality constraints. -/
theorem isSqpSubproblemSolution.feasible
    {g : Point} {B : Point →L[ℝ] Point}
    {A : Multiplier →L[ℝ] Point} {cHat : Multiplier} {d : Point}
    (h : isSqpSubproblemSolution g B A cHat d) :
    satisfiesSqpLinearizedConstraints A cHat d :=
  h.1

/-- A solution of the SQP subproblem minimizes the quadratic model over linearly feasible
directions. -/
theorem isSqpSubproblemSolution.objective_le
    {g : Point} {B : Point →L[ℝ] Point}
    {A : Multiplier →L[ℝ] Point} {cHat : Multiplier} {d : Point}
    (h : isSqpSubproblemSolution g B A cHat d)
    (d' : Point) (hd' : satisfiesSqpLinearizedConstraints A cHat d') :
    sqpSubproblemObjective g B d ≤ sqpSubproblemObjective g B d' :=
  h.2 d' hd'

/-- For all sufficiently large `k`, the SQP step `d k` minimizes the quadratic model
`d ↦ inner ℝ (g k) d + (1 / 2) * inner ℝ d (B k d)` subject to the active linearized
equalities `(activeJacobian (x k) xStar).adjoint d = -activeConstraintValues (x k) xStar`.
The two maps give the active Jacobian and constraint values at the iterate `x k`
and reference point `xStar`. -/
@[expose] def satisfiesEventualSqpSubproblemAssumption
    (x : ℕ → Point) (xStar : Point) (g : ℕ → Point)
    (B : ℕ → Point →L[ℝ] Point)
    (activeJacobian : Point → Point → Multiplier →L[ℝ] Point)
    (activeConstraintValues : Point → Point → Multiplier)
    (d : ℕ → Point) : Prop :=
  ∃ K : ℕ, ∀ k ≥ K,
    isSqpSubproblemSolution
      (g k) (B k)
      (activeJacobian (x k) xStar)
      (activeConstraintValues (x k) xStar)
      (d k)

/-- The eventual SQP subproblem assumption holds exactly when there is a threshold beyond
which every step `d k` solves the corresponding SQP subproblem. -/
theorem satisfiesEventualSqpSubproblemAssumption_iff
    (x : ℕ → Point) (xStar : Point) (g : ℕ → Point)
    (B : ℕ → Point →L[ℝ] Point)
    (activeJacobian : Point → Point → Multiplier →L[ℝ] Point)
    (activeConstraintValues : Point → Point → Multiplier)
    (d : ℕ → Point) :
    satisfiesEventualSqpSubproblemAssumption
        x xStar g B activeJacobian activeConstraintValues d ↔
      ∃ K : ℕ, ∀ k ≥ K,
        isSqpSubproblemSolution
          (g k) (B k)
          (activeJacobian (x k) xStar)
          (activeConstraintValues (x k) xStar)
          (d k) :=
  Iff.rfl

/-- `satisfiesEventualSqpSubproblemAssumption x xStar g B activeJacobian
activeConstraintValues d` gives the canonical `Filter.atTop` eventuality that `d k` solves the
corresponding SQP subproblem. -/
theorem satisfiesEventualSqpSubproblemAssumption.eventually
    {x : ℕ → Point} {xStar : Point} {g : ℕ → Point}
    {B : ℕ → Point →L[ℝ] Point}
    {activeJacobian : Point → Point → Multiplier →L[ℝ] Point}
    {activeConstraintValues : Point → Point → Multiplier}
    {d : ℕ → Point}
    (h :
      satisfiesEventualSqpSubproblemAssumption
        x xStar g B activeJacobian activeConstraintValues d) :
    ∀ᶠ k in Filter.atTop,
      isSqpSubproblemSolution
        (g k) (B k)
        (activeJacobian (x k) xStar)
        (activeConstraintValues (x k) xStar)
        (d k) := by
  rcases h with ⟨K, hK⟩
  exact Filter.eventually_atTop.2 ⟨K, fun k hk ↦ hK k hk⟩

/-- The eventual SQP subproblem assumption is equivalent to solving the corresponding
subproblem eventually along `Filter.atTop`. -/
theorem satisfiesEventualSqpSubproblemAssumption_iff_eventually
    (x : ℕ → Point) (xStar : Point) (g : ℕ → Point)
    (B : ℕ → Point →L[ℝ] Point)
    (activeJacobian : Point → Point → Multiplier →L[ℝ] Point)
    (activeConstraintValues : Point → Point → Multiplier)
    (d : ℕ → Point) :
    satisfiesEventualSqpSubproblemAssumption
        x xStar g B activeJacobian activeConstraintValues d ↔
      ∀ᶠ k in Filter.atTop,
        isSqpSubproblemSolution
          (g k) (B k)
          (activeJacobian (x k) xStar)
          (activeConstraintValues (x k) xStar)
          (d k) := by
  constructor
  · exact satisfiesEventualSqpSubproblemAssumption.eventually
  · rw [Filter.eventually_atTop]
    rintro ⟨K, hK⟩
    exact ⟨K, fun k hk ↦ hK k hk⟩

end Constraints
