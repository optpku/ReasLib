/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Normed.OrbitRecurrence
public import ReasLib.Analysis.Normed.FiniteSum

/-!
# Residual bounds for orbit recurrences

The residual combines the principal error of a bounded or finite orbit
recurrence with a finite sum over all branches except a distinguished one.
The principal error and the branch sum each receive half of the total
bound. The branch estimate multiplies a uniform bound by the number of
included branches. The finite recurrence also gives the residual estimate
when its initial error is written as a defect minus its filtered value.
-/

public section

open scoped BigOperators

universe u v w

/-- A bounded orbit residual combines a contracted defect-minus-filtered error
with finite non-distinguished branches, each part allocated half the residual budget. -/
structure BoundedOrbitResidual
    (ι : Type u) (Θ : Type v) (E : Type w)
    [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : Set Θ) where
  orbit : BoundedOrbitRecurrence Θ E K
  distinguished : ι
  branches : ι → Θ → E
  branchBound : ℝ
  residualBound : ℝ
  orbitBudget_le : orbit.budget ≤ residualBound / 2
  branch_norm_le : ∀ i, i ≠ distinguished → ∀ u ∈ K,
    ‖branches i u‖ ≤ branchBound
  branchBudget_le : ((Fintype.card ι : ℝ) - 1) * branchBound ≤ residualBound / 2

/-- At `x`, the principal error (the orbit defect minus its filtered value)
plus the sum of the non-distinguished branches. -/
@[expose] def BoundedOrbitResidual.residual
    {ι : Type u} {Θ : Type v} {E : Type w}
    [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set Θ} (certificate : BoundedOrbitResidual ι Θ E K) (x : Θ) : E :=
  certificate.orbit.defect x - certificate.orbit.filtered x +
    ∑ i, if i = certificate.distinguished then 0 else certificate.branches i x

/-- On a nonempty set, the bounded orbit recurrence supplies the principal half
of a residual bound. Uniform bounds on the non-distinguished branches and their
cardinality budget supply the other half. -/
theorem BoundedOrbitRecurrence.norm_residual_le
    {ι : Type u} {Θ : Type v} {E : Type w}
    [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set Θ}
    (orbit : BoundedOrbitRecurrence Θ E K)
    (hK : K.Nonempty)
    (distinguished : ι) (branches : ι → Θ → E)
    (branchBound residualBound : ℝ)
    (horbitBudget : orbit.budget ≤ residualBound / 2)
    (hbranch : ∀ i, i ≠ distinguished → ∀ u ∈ K,
      ‖branches i u‖ ≤ branchBound)
    (hbranchBudget : ((Fintype.card ι : ℝ) - 1) * branchBound ≤ residualBound / 2) :
    ∀ u ∈ K,
      ‖orbit.defect u - orbit.filtered u +
          ∑ i, if i = distinguished then 0 else branches i u‖ ≤ residualBound := by
  intro u hu
  have horbit : ‖orbit.defect u - orbit.filtered u‖ ≤ residualBound / 2 :=
    (orbit.error_norm_le hK u hu).trans horbitBudget
  exact LocalCutoff.GraphTransform.residual_norm_le_of_principal_and_nonDistinguished
    distinguished (orbit.defect u - orbit.filtered u) (fun i ↦ branches i u)
    branchBound residualBound horbit
    (fun i hi ↦ hbranch i hi u hu) hbranchBudget

/-- The bounded orbit and branch budgets control the full residual norm at every
point of the nonempty state set. -/
theorem BoundedOrbitResidual.norm_residual_le
    {ι : Type u} {Θ : Type v} {E : Type w}
    [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set Θ}
    (certificate : BoundedOrbitResidual ι Θ E K)
    (hK : K.Nonempty) :
    ∀ u ∈ K,
      ‖certificate.orbit.defect u - certificate.orbit.filtered u +
          ∑ i, if i = certificate.distinguished then 0 else
            certificate.branches i u‖ ≤ certificate.residualBound := by
  exact certificate.orbit.norm_residual_le hK certificate.distinguished certificate.branches
    certificate.branchBound certificate.residualBound certificate.orbitBudget_le
    certificate.branch_norm_le certificate.branchBudget_le

/-- A finite orbit residual combines a finite transported-increment recurrence
with the non-distinguished branches and their half-budget inequalities. -/
structure FiniteOrbitResidual
    (ι : Type u) (Θ : Type v) (E : Type w)
    [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E]
    (K : Set Θ) where
  orbit : FiniteOrbitRecurrence Θ E K
  distinguished : ι
  branches : ι → Θ → E
  branchBound : ℝ
  residualBound : ℝ
  orbitBudget_le : orbit.budget ≤ residualBound / 2
  branch_norm_le : ∀ i, i ≠ distinguished → ∀ u ∈ K,
    ‖branches i u‖ ≤ branchBound
  branchBudget_le :
    ((Fintype.card ι : ℝ) - 1) * branchBound ≤ residualBound / 2

/-- At `x`, the principal error of the finite orbit plus the sum of the
non-distinguished branches. -/
@[expose] def FiniteOrbitResidual.residual
    {ι : Type u} {Θ : Type v} {E : Type w}
    [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E]
    {K : Set Θ} (certificate : FiniteOrbitResidual ι Θ E K) (x : Θ) : E :=
  certificate.orbit.error x +
    ∑ i, if i = certificate.distinguished then 0 else certificate.branches i x

/-- The finite recurrence and non-distinguished branch budgets bound the full
residual norm at each initial state in the state set. -/
theorem FiniteOrbitResidual.norm_residual_le
    {ι : Type u} {Θ : Type v} {E : Type w}
    [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E]
    {K : Set Θ}
    (certificate : FiniteOrbitResidual ι Θ E K) :
    ∀ u ∈ K,
      ‖certificate.orbit.error u +
          ∑ i, if i = certificate.distinguished then 0 else
            certificate.branches i u‖ ≤ certificate.residualBound := by
  intro u hu
  have horbit : ‖certificate.orbit.error u‖ ≤ certificate.residualBound / 2 :=
    (certificate.orbit.error_norm_le hu).trans certificate.orbitBudget_le
  exact LocalCutoff.GraphTransform.residual_norm_le_of_principal_and_nonDistinguished
    certificate.distinguished (certificate.orbit.error u)
    (fun i ↦ certificate.branches i u) certificate.branchBound
    certificate.residualBound horbit
    (fun i hi ↦ certificate.branch_norm_le i hi u hu)
    certificate.branchBudget_le

/-- If the stored initial error equals the defect minus its filtered value on
the state set, the same residual norm bound holds with that difference as
the principal term. -/
theorem FiniteOrbitResidual.norm_residual_le_of_error_eq_sub
    {ι : Type u} {Θ : Type v} {E : Type w}
    [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E]
    {K : Set Θ}
    (certificate : FiniteOrbitResidual ι Θ E K)
    (defect filtered : Θ → E)
    (herror : ∀ u ∈ K, certificate.orbit.error u = defect u - filtered u) :
    ∀ u ∈ K,
      ‖defect u - filtered u +
          ∑ i, if i = certificate.distinguished then 0 else
            certificate.branches i u‖ ≤ certificate.residualBound := by
  intro u hu
  rw [← herror u hu]
  exact certificate.norm_residual_le u hu
