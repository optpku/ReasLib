/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Basic.Real.Basic

/-!
# Pivot selection for a negative-curvature direction

A pivot minimizes the difference between the corresponding diagonal entries
of the factorization and its diagonal correction. A nonnegative minimum
score records a stop. A negative score carries a candidate direction solving
`Lᵀ d = eₜ`, where `eₜ` is the coordinate vector at the selected pivot.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear
  Programming* (2006), Chapter 3
-/

@[expose] public section

/-- The score function `ψ_j = d_jj - e_jj` used to select the pivot index in the
negative curvature direction method. -/
def negativeCurvaturePivotScores {n : ℕ} (dDiag eDiag : Fin n → ℝ) : Fin n → ℝ :=
  fun j ↦ dDiag j - eDiag j

/-- The pivot score at index `j` is the difference `dDiag j - eDiag j`. -/
@[simp] theorem negativeCurvaturePivotScores_apply {n : ℕ}
    (dDiag eDiag : Fin n → ℝ) (j : Fin n) :
    negativeCurvaturePivotScores dDiag eDiag j = dDiag j - eDiag j := rfl

/-- The pivot index `t` is minimizing when its score is at most the score at every index. -/
def negativeCurvaturePivotIsMinimal {n : ℕ} (dDiag eDiag : Fin n → ℝ) (t : Fin n) : Prop :=
  ∀ j : Fin n,
    negativeCurvaturePivotScores dDiag eDiag t ≤ negativeCurvaturePivotScores dDiag eDiag j

/-- A pivot outcome at `t` records a stop for a nonnegative score or a direction `dk`
solving `L_kᵀ dk = e_t` for a negative score. -/
inductive NegativeCurvaturePivotOutcome {n : ℕ}
    (Lk : Matrix (Fin n) (Fin n) ℝ) (dDiag eDiag : Fin n → ℝ) (t : Fin n) : Type where
  /-- The pivot stops when the score at `t` is nonnegative. -/
  | stop
      (nonnegative : 0 ≤ negativeCurvaturePivotScores dDiag eDiag t) :
      NegativeCurvaturePivotOutcome Lk dDiag eDiag t
  /-- For a negative score at `t`, the outcome carries a direction `dk` solving
  `L_kᵀ dk = e_t`. -/
  | direction
      (negative : negativeCurvaturePivotScores dDiag eDiag t < 0)
      (dk : Fin n → ℝ)
      (solve_eq : (Matrix.transpose Lk).mulVec dk = Pi.single t (1 : ℝ)) :
      NegativeCurvaturePivotOutcome Lk dDiag eDiag t

/-- A negative curvature pivot step selects an index `t` minimizing
`ψ j = dDiag j - eDiag j`. It records a stop if `0 ≤ ψ t`, or a direction `dk`
solving `L_kᵀ dk = e_t` if `ψ t < 0`, where `e_t = Pi.single t 1`. -/
structure NegativeCurvaturePivotStep {n : ℕ}
    (Lk : Matrix (Fin n) (Fin n) ℝ) (dDiag eDiag : Fin n → ℝ) where
  /-- The selected pivot index. -/
  t : Fin n
  /-- The score at `t` is minimal among all scores. -/
  minimal : negativeCurvaturePivotIsMinimal dDiag eDiag t
  /-- The stop or direction outcome at the selected index. -/
  outcome : NegativeCurvaturePivotOutcome Lk dDiag eDiag t

/-- The recorded stop or direction outcome at the step's selected pivot index. -/
def NegativeCurvaturePivotStep.toOutcome {n : ℕ}
    {Lk : Matrix (Fin n) (Fin n) ℝ} {dDiag eDiag : Fin n → ℝ}
    (step : NegativeCurvaturePivotStep Lk dDiag eDiag) :
    NegativeCurvaturePivotOutcome Lk dDiag eDiag step.t :=
  step.outcome

/-- The selected pivot score is at most every other score. -/
theorem NegativeCurvaturePivotStep.pivotScore_le {n : ℕ}
    {Lk : Matrix (Fin n) (Fin n) ℝ} {dDiag eDiag : Fin n → ℝ}
    (step : NegativeCurvaturePivotStep Lk dDiag eDiag) (j : Fin n) :
    negativeCurvaturePivotScores dDiag eDiag step.t ≤ negativeCurvaturePivotScores dDiag eDiag j :=
  step.minimal j
