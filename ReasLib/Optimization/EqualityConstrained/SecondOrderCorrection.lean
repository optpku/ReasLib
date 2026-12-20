/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.EqualityConstrained.SQP
public import Mathlib.Analysis.Asymptotics.Defs

/-!
# Second-order correction for SQP

A second-order correction has norm of order at most the squared SQP step norm
and yields strict penalty decrease at the corrected trial point for all
sufficiently late iterates. The correction subproblem evaluates the quadratic
model at the sum of the original step and the correction, with an adjoint
constraint equation for the correction alone.

The module records multiplier equations for the two steps and derives a
projected equation by eliminating the constraint-gradient terms.
-/

public section

noncomputable section

open Asymptotics Filter

section Step

variable {Point : Type*}
variable [NormedAddCommGroup Point]

/-- For a penalty function `Pσ`, iterates `x` and SQP steps `d`, the sequence `dHat` is a
second-order correction if its norm is bounded asymptotically by the squared step norm and
`Pσ (x k + d k + dHat k) < Pσ (x k)` for all sufficiently large `k`. -/
@[expose] def IsSecondOrderCorrectionStep
    (Pσ : Point → ℝ) (x d dHat : ℕ → Point) : Prop :=
  IsBigO atTop (fun k ↦ ‖dHat k‖) (fun k ↦ ‖d k‖ ^ (2 : ℕ)) ∧
    ∀ᶠ k in atTop, Pσ (x k + d k + dHat k) < Pσ (x k)

/-- A second-order correction has norm bounded asymptotically by the squared SQP step norm. -/
theorem IsSecondOrderCorrectionStep.isBigO
    {Pσ : Point → ℝ} {x d dHat : ℕ → Point}
    (h : IsSecondOrderCorrectionStep Pσ x d dHat) :
    IsBigO atTop (fun k ↦ ‖dHat k‖) (fun k ↦ ‖d k‖ ^ (2 : ℕ)) :=
  h.1

/-- A second-order correction yields eventual strict decrease of the penalty at the corrected
iterates. -/
theorem IsSecondOrderCorrectionStep.penaltyDecrease
    {Pσ : Point → ℝ} {x d dHat : ℕ → Point}
    (h : IsSecondOrderCorrectionStep Pσ x d dHat) :
    ∀ᶠ k in atTop, Pσ (x k + d k + dHat k) < Pσ (x k) :=
  h.2

/-- The second-order correction criterion is equivalent to the quadratic size estimate and
eventual strict penalty decrease. -/
theorem isSecondOrderCorrectionStep_iff
    (Pσ : Point → ℝ) (x d dHat : ℕ → Point) :
    IsSecondOrderCorrectionStep Pσ x d dHat ↔
      IsBigO atTop (fun k ↦ ‖dHat k‖) (fun k ↦ ‖d k‖ ^ (2 : ℕ)) ∧
        ∀ᶠ k in atTop, Pσ (x k + d k + dHat k) < Pσ (x k) := by
  constructor
  · intro h
    exact ⟨h.isBigO, h.penaltyDecrease⟩
  · rintro ⟨isBigO, penaltyDecrease⟩
    exact ⟨isBigO, penaltyDecrease⟩

/-- The second-order correction criterion holds exactly when the quadratic size estimate holds
and the corrected iterate strictly decreases the penalty at every index from some threshold
onward. -/
theorem isSecondOrderCorrectionStep_iff_exists_eventually
    (Pσ : Point → ℝ) (x d dHat : ℕ → Point) :
    IsSecondOrderCorrectionStep Pσ x d dHat ↔
      IsBigO atTop (fun k ↦ ‖dHat k‖) (fun k ↦ ‖d k‖ ^ (2 : ℕ)) ∧
        ∃ K : ℕ, ∀ k : ℕ, K ≤ k → Pσ (x k + d k + dHat k) < Pσ (x k) := by
  rw [isSecondOrderCorrectionStep_iff, Filter.eventually_atTop]

end Step

section Objective

variable {Point : Type*}
variable [NormedAddCommGroup Point] [InnerProductSpace ℝ Point]

/-- The equality-constrained second-order correction objective
`dHat ↦ gkᵀ (dk + dHat) + (1 / 2) (dk + dHat)ᵀ Bk (dk + dHat)`. -/
@[expose] def secondOrderCorrectionObjective
    (gk dk : Point) (Bk : Point →L[ℝ] Point) (dHat : Point) : ℝ :=
  sqpSubproblemObjective gk Bk (dk + dHat)

/-- The second-order correction objective is the linear term plus half the quadratic term,
evaluated at the total step `dk + dHat`. -/
theorem secondOrderCorrectionObjective_eq
    (gk dk : Point) (Bk : Point →L[ℝ] Point) (dHat : Point) :
    secondOrderCorrectionObjective gk dk Bk dHat =
      inner ℝ gk (dk + dHat) +
        (1 / 2 : ℝ) * inner ℝ (dk + dHat) (Bk (dk + dHat)) :=
  sqpSubproblemObjective_apply gk Bk (dk + dHat)

end Objective

section Subproblem

variable {Point Multiplier : Type*}
variable [NormedAddCommGroup Point] [InnerProductSpace ℝ Point] [CompleteSpace Point]
variable [NormedAddCommGroup Multiplier] [InnerProductSpace ℝ Multiplier]
  [CompleteSpace Multiplier]

/-- A correction vector `dHat` solves the equality-constrained second-order correction
subproblem if it satisfies `Ak.adjoint dHat = -cNext` and minimizes the shifted quadratic model
over all correction vectors satisfying that equation. -/
@[expose] def IsSecondOrderCorrectionSubproblemSolution
    (gk dk : Point) (Bk : Point →L[ℝ] Point)
    (Ak : Multiplier →L[ℝ] Point) (cNext : Multiplier) (dHat : Point) : Prop :=
  satisfiesSqpLinearizedConstraints Ak cNext dHat ∧
    ∀ d' : Point, satisfiesSqpLinearizedConstraints Ak cNext d' →
      secondOrderCorrectionObjective gk dk Bk dHat ≤
        secondOrderCorrectionObjective gk dk Bk d'

/-- The second-order correction solution predicate is equivalent to equality feasibility of
the candidate and global minimality of its shifted quadratic objective among feasible corrections. -/
theorem isSecondOrderCorrectionSubproblemSolution_iff
    (gk dk : Point) (Bk : Point →L[ℝ] Point)
    (Ak : Multiplier →L[ℝ] Point) (cNext : Multiplier) (dHat : Point) :
    IsSecondOrderCorrectionSubproblemSolution gk dk Bk Ak cNext dHat ↔
      satisfiesSqpLinearizedConstraints Ak cNext dHat ∧
        ∀ d' : Point, satisfiesSqpLinearizedConstraints Ak cNext d' →
          secondOrderCorrectionObjective gk dk Bk dHat ≤
            secondOrderCorrectionObjective gk dk Bk d' := Iff.rfl

/-- A solution of the second-order correction subproblem satisfies the adjoint equation
`Ak.adjoint dHat = -cNext`. -/
theorem IsSecondOrderCorrectionSubproblemSolution.feasible
    {gk dk : Point} {Bk : Point →L[ℝ] Point}
    {Ak : Multiplier →L[ℝ] Point} {cNext : Multiplier} {dHat : Point}
    (h : IsSecondOrderCorrectionSubproblemSolution gk dk Bk Ak cNext dHat) :
    satisfiesSqpLinearizedConstraints Ak cNext dHat :=
  h.1

/-- A solution of the second-order correction subproblem minimizes the shifted quadratic model
over all equality-feasible correction vectors. -/
theorem IsSecondOrderCorrectionSubproblemSolution.objective_le
    {gk dk : Point} {Bk : Point →L[ℝ] Point}
    {Ak : Multiplier →L[ℝ] Point} {cNext : Multiplier} {dHat : Point}
    (h : IsSecondOrderCorrectionSubproblemSolution gk dk Bk Ak cNext dHat)
    (d' : Point) (hd' : satisfiesSqpLinearizedConstraints Ak cNext d') :
    secondOrderCorrectionObjective gk dk Bk dHat ≤
      secondOrderCorrectionObjective gk dk Bk d' :=
  h.2 d' hd'

/-- The paired equality-constrained SQP multiplier conditions assert the existence of two
multipliers satisfying stationarity at the base step `dk` and the total step `dk + dHat`,
along with adjoint feasibility for `dk` at `ck` and for `dHat` at `cNext`. -/
@[expose] def satisfiesSecondOrderCorrectionMultiplierEquations
    (gk dk dHat : Point)
    (Bk : Point →L[ℝ] Point)
    (Ak : Multiplier →L[ℝ] Point)
    (ck cNext : Multiplier) : Prop :=
    ∃ lam lamHat : Multiplier,
      Bk dk = -gk + Ak lam ∧
        satisfiesSqpLinearizedConstraints Ak ck dk ∧
        Bk dk + Bk dHat = -gk + Ak lamHat ∧
        satisfiesSqpLinearizedConstraints Ak cNext dHat

/-- The paired multiplier conditions are equivalent to existence of multipliers satisfying
both stationarity equations and the adjoint equations `Ak.adjoint dk = -ck` and
`Ak.adjoint dHat = -cNext`. -/
theorem satisfiesSecondOrderCorrectionMultiplierEquations_iff
    (gk dk dHat : Point)
    (Bk : Point →L[ℝ] Point)
    (Ak : Multiplier →L[ℝ] Point)
    (ck cNext : Multiplier) :
    satisfiesSecondOrderCorrectionMultiplierEquations gk dk dHat Bk Ak ck cNext ↔
      ∃ lam lamHat : Multiplier,
        Bk dk = -gk + Ak lam ∧
          Ak.adjoint dk = -ck ∧
          Bk dk + Bk dHat = -gk + Ak lamHat ∧
          Ak.adjoint dHat = -cNext := by
  rw [satisfiesSecondOrderCorrectionMultiplierEquations, satisfiesSqpLinearizedConstraints_iff,
    satisfiesSqpLinearizedConstraints_iff]

/-- The paired multiplier conditions imply base SQP feasibility `Ak.adjoint dk = -ck`. -/
theorem satisfiesSecondOrderCorrectionMultiplierEquations_baseFeasibility
    (gk dk dHat : Point)
    (Bk : Point →L[ℝ] Point)
    (Ak : Multiplier →L[ℝ] Point)
    (ck cNext : Multiplier)
    (hMultipliers :
      satisfiesSecondOrderCorrectionMultiplierEquations gk dk dHat Bk Ak ck cNext) :
    satisfiesSqpLinearizedConstraints Ak ck dk := by
  rcases hMultipliers with ⟨_, _, _, hFeasible, _, _⟩
  exact hFeasible

/-- The paired multiplier conditions imply correction feasibility `Ak.adjoint dHat = -cNext`. -/
theorem satisfiesSecondOrderCorrectionMultiplierEquations_correctionFeasibility
    (gk dk dHat : Point)
    (Bk : Point →L[ℝ] Point)
    (Ak : Multiplier →L[ℝ] Point)
    (ck cNext : Multiplier)
    (hMultipliers :
      satisfiesSecondOrderCorrectionMultiplierEquations gk dk dHat Bk Ak ck cNext) :
    satisfiesSqpLinearizedConstraints Ak cNext dHat := by
  rcases hMultipliers with ⟨_, _, _, _, _, hFeasible⟩
  exact hFeasible

/-- If `projector` annihilates the range of `Ak`, the base and corrected stationarity equations
imply `projector (Bk dHat) = 0`. -/
theorem projectedSecondOrderCorrection_eq_zero_of_multiplierEquations
    (projector : Point →L[ℝ] Point)
    (gk dk dHat : Point)
    (Bk : Point →L[ℝ] Point)
    (Ak : Multiplier →L[ℝ] Point)
    (ck cNext : Multiplier)
    (hProjectorA : ∀ μ : Multiplier, projector (Ak μ) = 0)
    (hMultipliers :
      satisfiesSecondOrderCorrectionMultiplierEquations gk dk dHat Bk Ak ck cNext) :
    projector (Bk dHat) = 0 := by
  rcases hMultipliers with ⟨lam, lamHat, hBaseStationarity, _, hCorrectionStationarity, _⟩
  have hBaseProjected : projector (Bk dk) = projector (-gk) := by
    have h := congrArg projector hBaseStationarity
    rw [projector.map_add (-gk) (Ak lam), hProjectorA lam, add_zero] at h
    exact h
  have hCorrectionProjected :
      projector (Bk dk) + projector (Bk dHat) = projector (-gk) := by
    have h := congrArg projector hCorrectionStationarity
    rw [projector.map_add (Bk dk) (Bk dHat), projector.map_add (-gk) (Ak lamHat),
      hProjectorA lamHat, add_zero] at h
    exact h
  have hCancel :
      projector (Bk dk) + projector (Bk dHat) = projector (Bk dk) + 0 := by
    calc
      projector (Bk dk) + projector (Bk dHat) = projector (-gk) := hCorrectionProjected
      _ = projector (Bk dk) := hBaseProjected.symm
      _ = projector (Bk dk) + 0 := by simp
  exact add_left_cancel hCancel

end Subproblem
