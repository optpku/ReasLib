/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.IntegerProgramming.SupportCut
public import ReasLib.Optimization.Algorithms.CuttingPlane.Gomory

/-!
# Lexicographic cutting-plane runs with support cuts

A run for a bounded pure integer program selects the first fractional
coordinate of the tableau solution and intersects the relaxation with the
support cut given by the nonintegral coefficients of that row. The run
records strict lexicographic progress at fractional steps and a bound on
the selected coordinate once earlier coordinates stabilize at integers.

If Gomory fractional-cut data realize the same relaxation updates, the
associated Gomory run has the same stopping stages and yields finite
termination of the support-cut run.
-/

@[expose] public section

open IsLocalization
open ReasLib.Optimization.IntegerProgramming

/-- A stage-indexed lexicographic cutting-plane run for a bounded pure integer program. Each
nonterminal step adjoins the support cut from the selected tableau row, whose recorded rational
right-hand side is positive and nonintegral. -/
structure SupportCutLexicographicCuttingPlaneMethod (n : ℕ) where
  feasibleRegion : Set (Fin (n + 1) → ℝ)
  bounded_feasibleRegion : Bornology.IsBounded feasibleRegion
  relaxation : ℕ → Set (Fin n → ℝ)
  iterates : ℕ → Fin (n + 1) → ℝ
  iterates_mem_feasibleRegion : ∀ t : ℕ, iterates t ∈ feasibleRegion
  iterates_mem_relaxation : ∀ t : ℕ, (fun j ↦ iterates t j.succ) ∈ relaxation t
  selectedRow : ℕ → Option (Fin (n + 1))
  selectedRow_none_iff :
    ∀ t : ℕ, selectedRow t = none ↔
      ∀ k : Fin (n + 1), iterates t k ∈ Set.range (Int.cast : ℤ → ℝ)
  cutCoeff : ℕ → Fin n → ℚ
  cutRhs : ℕ → ℚ
  selectedRow_cutRhs_pos :
    ∀ ⦃t : ℕ⦄ ⦃k : Fin (n + 1)⦄, selectedRow t = some k → 0 < cutRhs t
  selectedRow_cutRhs_nonintegral :
    ∀ ⦃t : ℕ⦄ ⦃k : Fin (n + 1)⦄, selectedRow t = some k → ¬ IsInteger ℤ (cutRhs t)
  relaxation_step :
    ∀ ⦃t : ℕ⦄ ⦃k : Fin (n + 1)⦄, selectedRow t = some k →
      relaxation (t + 1) =
        relaxation t ∩ nonintegralCoefficientSupportCut (cutCoeff t)
  lexicographically_nonincreasing :
    ∀ t : ℕ, toLex (iterates (t + 1)) ≤ toLex (iterates t)
  selectedRow_spec :
    ∀ ⦃t : ℕ⦄ ⦃k : Fin (n + 1)⦄, selectedRow t = some k →
      (∀ i : Fin (n + 1), i < k → iterates t i ∈ Set.range (Int.cast : ℤ → ℝ)) ∧
        iterates t k ∉ Set.range (Int.cast : ℤ → ℝ)
  strict_progress_on_fractional_step :
    ∀ ⦃t : ℕ⦄ ⦃k : Fin (n + 1)⦄, selectedRow t = some k →
      toLex (iterates (t + 1)) < toLex (iterates t)
  selectedRow_eventually_forces_floor :
    ∀ ⦃t : ℕ⦄ ⦃k : Fin (n + 1)⦄,
      selectedRow t = some k →
      ∀ {m : ℤ},
      iterates t k < (m : ℝ) + 1 →
      (∀ i : Fin (n + 1), i < k →
        ∃ z : ℤ, ∀ s ≥ t + 1, iterates s i = (z : ℝ)) →
      ∀ s ≥ t + 1, iterates s k ≤ (m : ℝ)

namespace SupportCutLexicographicCuttingPlaneMethod

/-- A support-cut lexicographic run stops at stage `t` when no tableau row is selected for the
next support cut. -/
def StopsAt
    {n : ℕ} (A : SupportCutLexicographicCuttingPlaneMethod n) (t : ℕ) : Prop :=
  A.selectedRow t = none

/-- Gomory cut data satisfying the Gomory step equation for the same relaxations give a
Gomory lexicographic run with the original feasible region, relaxations, iterates and row selector. -/
def toGomory
    {n : ℕ} (A : SupportCutLexicographicCuttingPlaneMethod n)
    (cutColumns : ℕ → Finset (Fin n))
    (gomoryCutCoeff : ℕ → Fin n → ℚ)
    (gomoryCutRhs : ℕ → ℚ)
    (gomory_relaxation_step :
      ∀ ⦃t : ℕ⦄ ⦃k : Fin (n + 1)⦄, A.selectedRow t = some k →
        A.relaxation (t + 1) =
          A.relaxation t ∩ gomory_fractional_cut (cutColumns t) (gomoryCutCoeff t)
            (gomoryCutRhs t)) :
    GomoryLexicographicCuttingPlaneMethod n where
  feasibleRegion := A.feasibleRegion
  bounded_feasibleRegion := A.bounded_feasibleRegion
  relaxation := A.relaxation
  iterates := A.iterates
  iterates_mem_feasibleRegion := A.iterates_mem_feasibleRegion
  iterates_mem_relaxation := A.iterates_mem_relaxation
  selectedRow := A.selectedRow
  selectedRow_none_iff := A.selectedRow_none_iff
  cutColumns := cutColumns
  cutCoeff := gomoryCutCoeff
  cutRhs := gomoryCutRhs
  relaxation_step := gomory_relaxation_step
  lexicographically_nonincreasing := A.lexicographically_nonincreasing
  selectedRow_spec := A.selectedRow_spec
  strict_progress_on_fractional_step := A.strict_progress_on_fractional_step
  selectedRow_eventually_forces_floor := A.selectedRow_eventually_forces_floor

/-- A support-cut run and its associated Gomory run stop at exactly the same stages. -/
@[simp] theorem toGomory_stopsAt_iff
    {n : ℕ} (A : SupportCutLexicographicCuttingPlaneMethod n)
    (cutColumns : ℕ → Finset (Fin n))
    (gomoryCutCoeff : ℕ → Fin n → ℚ)
    (gomoryCutRhs : ℕ → ℚ)
    (gomory_relaxation_step :
      ∀ ⦃t : ℕ⦄ ⦃k : Fin (n + 1)⦄, A.selectedRow t = some k →
        A.relaxation (t + 1) =
          A.relaxation t ∩ gomory_fractional_cut (cutColumns t) (gomoryCutCoeff t)
            (gomoryCutRhs t))
    (t : ℕ) :
    (A.toGomory cutColumns gomoryCutCoeff gomoryCutRhs
      gomory_relaxation_step).StopsAt t ↔
      A.StopsAt t :=
  Iff.rfl

/-- A lexicographic support-cut run for a bounded pure integer program has a finite stopping
stage if Gomory cut data also satisfy the Gomory step equation for the same relaxations and
selected rows. -/
theorem terminates
    {n : ℕ} (A : SupportCutLexicographicCuttingPlaneMethod n)
    (cutColumns : ℕ → Finset (Fin n))
    (gomoryCutCoeff : ℕ → Fin n → ℚ)
    (gomoryCutRhs : ℕ → ℚ)
    (gomory_relaxation_step :
      ∀ ⦃t : ℕ⦄ ⦃k : Fin (n + 1)⦄, A.selectedRow t = some k →
        A.relaxation (t + 1) =
          A.relaxation t ∩ gomory_fractional_cut (cutColumns t) (gomoryCutCoeff t)
            (gomoryCutRhs t)) :
    ∃ T : ℕ, A.StopsAt T := by
  obtain ⟨T, hT⟩ :=
    gomory_lexicographic_cutting_plane_method_terminates
      (A.toGomory cutColumns gomoryCutCoeff gomoryCutRhs gomory_relaxation_step)
  exact ⟨T, (A.toGomory_stopsAt_iff cutColumns gomoryCutCoeff gomoryCutRhs
    gomory_relaxation_step T).mp hT⟩

end SupportCutLexicographicCuttingPlaneMethod
