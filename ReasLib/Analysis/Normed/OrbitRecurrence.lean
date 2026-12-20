/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.SpecificLimits.AffineRecurrence
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Error bounds along invariant orbits

A bounded error on an invariant set is controlled by a uniform budget if it
equals a contracted successor error plus a forcing term bounded by the budget
times the contraction gap. The finite-step version bounds the initial error
by the geometrically weighted terminal error and the accumulated forcing.
-/

public section

open scoped BigOperators

universe u v

/-- A bounded defect-minus-filtered error on an invariant set decomposes into
a contracted successor error and a forcing term controlled by a uniform budget. -/
structure BoundedOrbitRecurrence
    (Θ : Type u) (E : Type v) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : Set Θ) where
  step : Θ → Θ
  defect : Θ → E
  filtered : Θ → E
  contraction : ℝ
  budget : ℝ
  forcing : Θ → E
  contraction_nonneg : 0 ≤ contraction
  contraction_lt_one : contraction < 1
  step_mem : ∀ u, u ∈ K → step u ∈ K
  bounded : ∃ M : ℝ, ∀ u ∈ K, ‖defect u - filtered u‖ ≤ M
  decomposition : ∀ u ∈ K,
    defect u - filtered u =
      contraction • (defect (step u) - filtered (step u)) + forcing u
  forcing_norm_le : ∀ u ∈ K, ‖forcing u‖ ≤ (1 - contraction) * budget

/-- The pointwise defect minus its filtered value. -/
@[expose] def BoundedOrbitRecurrence.error
    {Θ : Type u} {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set Θ} (certificate : BoundedOrbitRecurrence Θ E K) (x : Θ) : E :=
  certificate.defect x - certificate.filtered x

/-- A bounded norm recurrence on a nonempty invariant set absorbs its
contracted successor error into a uniform budget when the forcing is bounded
by the budget times the contraction gap. -/
theorem norm_le_of_bounded_orbit_recurrence
    {Θ : Type u} {E : Type v} [NormedAddCommGroup E]
    {K : Set Θ} (step : Θ → Θ) (defect filtered : Θ → E)
    (contraction budget forcingBound : ℝ)
    (contraction_nonneg : 0 ≤ contraction)
    (contraction_lt_one : contraction < 1)
    (forcingBound_le : forcingBound ≤ (1 - contraction) * budget)
    (step_mem : ∀ u, u ∈ K → step u ∈ K)
    (bounded : ∃ M : ℝ, ∀ u ∈ K, ‖defect u - filtered u‖ ≤ M)
    (recurrence : ∀ u ∈ K,
      ‖defect u - filtered u‖ ≤
        contraction * ‖defect (step u) - filtered (step u)‖ +
          forcingBound)
    (hK : K.Nonempty) :
    ∀ u ∈ K, ‖defect u - filtered u‖ ≤ budget := by
  let F : Θ → ℝ := fun x ↦ ‖defect x - filtered x‖
  have hbounded : BddAbove (F '' K) := by
    obtain ⟨M, hM⟩ := bounded
    refine ⟨M, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact hM x hx
  have hgap : 0 < 1 - contraction := sub_pos.mpr contraction_lt_one
  intro x hx
  exact (AffineRecurrence.le_of_bounded (F := F) (g := fun _ ↦ forcingBound)
    contraction_nonneg contraction_lt_one (fun _ hx ↦ step_mem _ hx) hbounded hK recurrence
    (fun _ _ ↦ le_rfl) x hx).trans <|
      (div_le_iff₀ hgap).2 (by simpa only [mul_comm budget] using forcingBound_le)

/-- On a nonempty invariant set, the recurrence and forcing bound control
the norm of the defect minus its filtered value by the supplied budget. -/
theorem BoundedOrbitRecurrence.error_norm_le
    {Θ : Type u} {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set Θ} (certificate : BoundedOrbitRecurrence Θ E K)
    (hK : K.Nonempty) :
    ∀ u ∈ K, ‖certificate.defect u - certificate.filtered u‖ ≤
      certificate.budget := by
  have hrecurrence : ∀ u ∈ K,
      ‖certificate.error u‖ ≤
        certificate.contraction * ‖certificate.error (certificate.step u)‖ +
          (1 - certificate.contraction) * certificate.budget := by
    intro u hu
    unfold BoundedOrbitRecurrence.error
    rw [certificate.decomposition u hu]
    calc
      ‖certificate.contraction •
            (certificate.defect (certificate.step u) -
              certificate.filtered (certificate.step u)) +
          certificate.forcing u‖ ≤
          ‖certificate.contraction •
              (certificate.defect (certificate.step u) -
                certificate.filtered (certificate.step u))‖ +
            ‖certificate.forcing u‖ := norm_add_le _ _
      _ = |certificate.contraction| *
            ‖certificate.defect (certificate.step u) -
              certificate.filtered (certificate.step u)‖ +
            ‖certificate.forcing u‖ := by
        rw [norm_smul, Real.norm_eq_abs]
      _ ≤ certificate.contraction *
            ‖certificate.defect (certificate.step u) -
              certificate.filtered (certificate.step u)‖ +
            (1 - certificate.contraction) * certificate.budget := by
        rw [abs_of_nonneg certificate.contraction_nonneg]
        exact add_le_add le_rfl (certificate.forcing_norm_le u hu)
  exact norm_le_of_bounded_orbit_recurrence
    certificate.step certificate.defect certificate.filtered certificate.contraction
    certificate.budget ((1 - certificate.contraction) * certificate.budget)
    certificate.contraction_nonneg certificate.contraction_lt_one le_rfl
    certificate.step_mem certificate.bounded hrecurrence hK

/-- Uniform bounds on a forcing term on a set and on its complement combine
into the same bound everywhere. -/
theorem forcing_norm_le_of_mem_or_not_mem
    {Θ : Type u} {E : Type v} [NormedAddCommGroup E]
    (K : Set Θ) (forcing : Θ → E) (forcingBound : ℝ)
    (hcompact : ∀ u ∈ K, ‖forcing u‖ ≤ forcingBound)
    (hexterior : ∀ u ∉ K, ‖forcing u‖ ≤ forcingBound) :
    ∀ u, ‖forcing u‖ ≤ forcingBound := by
  intro u
  by_cases hu : u ∈ K
  · exact hcompact u hu
  · exact hexterior u hu

/-- A finite norm recurrence on an invariant set with an explicit terminal
estimate and a budget for the weighted terminal error and accumulated forcing. -/
structure FiniteOrbitRecurrence
    (Θ : Type u) (E : Type v) [NormedAddCommGroup E] (K : Set Θ) where
  step : Θ → Θ
  error : Θ → E
  contraction : ℝ
  forcingBound : ℝ
  budget : ℝ
  steps : ℕ
  contraction_nonneg : 0 ≤ contraction
  step_mem : ∀ u, u ∈ K → step u ∈ K
  recurrence : ∀ u ∈ K,
    ‖error u‖ ≤ contraction * ‖error (step u)‖ + forcingBound
  terminalBound : ℝ
  terminal_norm_le : ∀ u ∈ K,
    ‖error ((step^[steps]) u)‖ ≤ terminalBound
  weighted_budget_le :
    contraction ^ steps * terminalBound +
        (∑ j ∈ Finset.range steps, contraction ^ j) * forcingBound ≤ budget

/-- The geometric budget required by the terminal bound and the uniform
forcing bound at the prescribed number of steps. -/
@[expose] noncomputable def FiniteOrbitRecurrence.requiredBudget
    {Θ : Type u} {E : Type v} [NormedAddCommGroup E]
    {K : Set Θ} (certificate : FiniteOrbitRecurrence Θ E K) : ℝ :=
  certificate.contraction ^ certificate.steps * certificate.terminalBound +
    (∑ j ∈ Finset.range certificate.steps, certificate.contraction ^ j) *
      certificate.forcingBound

/-- The finite recurrence bounds the initial error by the supplied budget
using the terminal estimate and the geometric sum of the forcing bounds. -/
theorem FiniteOrbitRecurrence.error_norm_le
    {Θ : Type u} {E : Type v} [NormedAddCommGroup E]
    {K : Set Θ}
    (certificate : FiniteOrbitRecurrence Θ E K)
    {u : Θ} (hu : u ∈ K) : ‖certificate.error u‖ ≤ certificate.budget := by
  have hiterate := AffineRecurrence.le_iterate
    (F := fun x ↦ ‖certificate.error x‖) (g := fun _ ↦ certificate.forcingBound)
    certificate.contraction_nonneg (fun _ hx ↦ certificate.step_mem _ hx) certificate.recurrence
    certificate.steps hu
  calc
    ‖certificate.error u‖ ≤ certificate.contraction ^ certificate.steps *
          ‖certificate.error ((certificate.step^[certificate.steps]) u)‖ +
        (∑ j ∈ Finset.range certificate.steps, certificate.contraction ^ j) *
          certificate.forcingBound := by
      rw [Finset.sum_mul]
      exact hiterate
    _ ≤ certificate.requiredBudget :=
      add_le_add
        (mul_le_mul_of_nonneg_left (certificate.terminal_norm_le u hu)
          (pow_nonneg certificate.contraction_nonneg _)) le_rfl
    _ ≤ certificate.budget := certificate.weighted_budget_le
