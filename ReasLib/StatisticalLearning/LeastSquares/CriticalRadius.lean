/-
Copyright (c) 2026 Yuanhe Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, lean-stat-learning-theory, Yuanhe Zhang, Jason D. Lee, Fanghui Liu
-/
import ReasLib.StatisticalLearning.LeastSquares.Localization
import ReasLib.StatisticalLearning.LeastSquares.BasicInequality
import ReasLib.StatisticalLearning.LeastSquares.SubGaussianity
import ReasLib.StatisticalLearning.LeastSquares.DudleyApplication

/-!
# Critical Radius for Least Squares

The critical radius δ* is the real infimum of the positive radii satisfying the critical
inequality G_n(δ)/δ ≤ δ/(2σ), where G_n(δ) is the local Gaussian complexity.
If the infimum is positive and satisfies the inequality, it is the least feasible radius.

## Main Definitions

* `CriticalInequalitySet` - The set S = {δ > 0 : G_n(δ)/δ ≤ δ/(2σ)}
* `criticalRadius` - The infimum of the critical inequality set
* `CriticalRadiusExists` - Positive attainment of the infimum

## Main Results

* `criticalRadius_le_of_satisfies_CI` - Critical radius is a lower bound for CI solutions
* `criticalRadiusExists_iff_isLeast` - Characterization of attainment by leastness
* `critical_radius_exists_of_complexity_bound` - Existence of a positive solution for
  positive σ and a nonnegative uniform complexity bound at all positive radii
* `CriticalInequalitySet_nonempty_of_bounded` - Nonemptiness under the same hypotheses
-/

open MeasureTheory Finset BigOperators Real

namespace LeastSquares

variable {n : ℕ} {X : Type*}

/-! ## Critical Inequality Set -/

/-- S = {δ > 0 : G_n(δ)/δ ≤ δ/(2σ)} -/
def CriticalInequalitySet (n : ℕ) (σ : ℝ) (H : Set (X → ℝ)) (x : Fin n → X) : Set ℝ :=
  {δ | 0 < δ ∧ satisfiesCriticalInequality n σ δ H x}

/-- Every radius in the critical inequality set is positive. -/
lemma CriticalInequalitySet_subset_pos {n : ℕ} {σ : ℝ} {H : Set (X → ℝ)} {x : Fin n → X} :
    CriticalInequalitySet n σ H x ⊆ Set.Ioi 0 :=
  fun _ hδ => hδ.1

/-- Zero is a lower bound for the critical inequality set. -/
lemma CriticalInequalitySet_bddBelow {n : ℕ} {σ : ℝ} {H : Set (X → ℝ)} {x : Fin n → X} :
    BddBelow (CriticalInequalitySet n σ H x) :=
  ⟨0, fun _ hδ => le_of_lt hδ.1⟩

/-! ## Critical Radius -/

/-- The critical radius δ* is the real infimum of the positive solutions of the critical inequality. -/
noncomputable def criticalRadius (n : ℕ) (σ : ℝ) (H : Set (X → ℝ)) (x : Fin n → X) : ℝ :=
  sInf (CriticalInequalitySet n σ H x)

/-! ## Basic Properties -/

/-- The critical radius is at most any positive radius satisfying the critical inequality. -/
lemma criticalRadius_le_of_satisfies_CI {n : ℕ} {σ : ℝ} {H : Set (X → ℝ)} {x : Fin n → X}
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_CI : satisfiesCriticalInequality n σ δ H x) :
    criticalRadius n σ H x ≤ δ := by
  apply csInf_le CriticalInequalitySet_bddBelow
  exact ⟨hδ_pos, hδ_CI⟩

/-- The critical radius is a lower bound for the critical inequality set. -/
lemma criticalRadius_smallest {n : ℕ} {σ : ℝ} {H : Set (X → ℝ)} {x : Fin n → X}
    {δ' : ℝ} (hδ' : δ' ∈ CriticalInequalitySet n σ H x) :
    criticalRadius n σ H x ≤ δ' :=
  csInf_le CriticalInequalitySet_bddBelow hδ'

/-! ## Existence Conditions

The proposition `CriticalRadiusExists` records nonemptiness of the critical inequality set,
positivity of its infimum, and the critical inequality at that infimum.
-/

/-- The critical inequality set is nonempty, and its infimum is positive and satisfies
the critical inequality. -/
structure CriticalRadiusExists (n : ℕ) (σ : ℝ) (H : Set (X → ℝ)) (x : Fin n → X) : Prop where
  nonempty : (CriticalInequalitySet n σ H x).Nonempty
  pos : 0 < criticalRadius n σ H x
  satisfies_CI : satisfiesCriticalInequality n σ (criticalRadius n σ H x) H x

/-- If the infimum belongs to the critical inequality set, the set is nonempty and the
critical radius is a positive solution of the critical inequality. -/
def CriticalRadiusExists.of_mem {n : ℕ} {σ : ℝ} {H : Set (X → ℝ)} {x : Fin n → X}
    (hmem : criticalRadius n σ H x ∈ CriticalInequalitySet n σ H x) :
    CriticalRadiusExists n σ H x :=
  ⟨⟨criticalRadius n σ H x, hmem⟩, hmem.1, hmem.2⟩

/-- An attained critical radius is positive. -/
lemma criticalRadius_pos_of_exists {n : ℕ} {σ : ℝ} {H : Set (X → ℝ)} {x : Fin n → X}
    (h : CriticalRadiusExists n σ H x) :
    0 < criticalRadius n σ H x :=
  h.pos

/-- An attained critical radius satisfies the critical inequality. -/
lemma criticalRadius_satisfies_CI_of_exists {n : ℕ} {σ : ℝ} {H : Set (X → ℝ)} {x : Fin n → X}
    (h : CriticalRadiusExists n σ H x) :
    satisfiesCriticalInequality n σ (criticalRadius n σ H x) H x :=
  h.satisfies_CI

/-- The critical radius satisfies the attainment conditions exactly when it is the least
element of the critical inequality set. -/
lemma criticalRadiusExists_iff_isLeast {n : ℕ} {σ : ℝ} {H : Set (X → ℝ)} {x : Fin n → X} :
    CriticalRadiusExists n σ H x ↔
      IsLeast (CriticalInequalitySet n σ H x) (criticalRadius n σ H x) := by
  constructor
  · intro h
    exact ⟨⟨h.pos, h.satisfies_CI⟩, fun _ hδ => criticalRadius_smallest hδ⟩
  · exact fun h => CriticalRadiusExists.of_mem h.1

/-! ## Existence Theorems

If σ > 0 and G_n(δ) ≤ M for every positive δ with M ≥ 0, the upper bound M/δ
for G_n(δ)/δ falls below δ/(2σ) for sufficiently large δ.
-/

/-- For positive σ, a nonnegative uniform upper bound on local Gaussian complexity at all
positive radii guarantees a positive radius satisfying the critical inequality. -/
lemma critical_radius_exists_of_complexity_bound {n : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {H : Set (X → ℝ)} {x : Fin n → X}
    {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ δ : ℝ, 0 < δ → LocalGaussianComplexity n H δ x ≤ M) :
    ∃ δ : ℝ, 0 < δ ∧ satisfiesCriticalInequality n σ δ H x := by
  set δ := max 1 (2 * Real.sqrt (2 * σ * M))
  use δ
  constructor
  · -- δ > 0
    apply lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  · -- satisfiesCriticalInequality
    unfold satisfiesCriticalInequality
    have hδ_pos : 0 < δ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hδ_ge : δ ≥ 2 * Real.sqrt (2 * σ * M) := le_max_right _ _
    -- G_n(δ)/δ ≤ M/δ
    have h1 : LocalGaussianComplexity n H δ x / δ ≤ M / δ := by
      apply div_le_div_of_nonneg_right (hbound δ hδ_pos) (le_of_lt hδ_pos)
    -- M/δ ≤ δ/(2σ) ⟺ 2σM ≤ δ²
    have h2 : M / δ ≤ δ / (2 * σ) := by
      rw [div_le_div_iff₀ hδ_pos (by linarith : 0 < 2 * σ)]
      calc M * (2 * σ) = 2 * σ * M := by ring
        _ ≤ (2 * Real.sqrt (2 * σ * M)) ^ 2 := by
          by_cases hM0 : M = 0
          · simp [hM0]
          · have hpos : 0 < 2 * σ * M := by positivity
            rw [mul_pow, sq_sqrt (le_of_lt hpos)]
            nlinarith [sq_nonneg (Real.sqrt (2 * σ * M))]
        _ ≤ δ ^ 2 := by
          have h_sqrt_nonneg : 0 ≤ 2 * Real.sqrt (2 * σ * M) := by positivity
          exact sq_le_sq' (by linarith) hδ_ge
        _ = δ * δ := sq δ
    linarith

/-- For positive σ, a nonnegative uniform upper bound on local Gaussian complexity at all
positive radii makes the critical inequality set nonempty. -/
lemma CriticalInequalitySet_nonempty_of_bounded {n : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {H : Set (X → ℝ)} {x : Fin n → X}
    {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ δ : ℝ, 0 < δ → LocalGaussianComplexity n H δ x ≤ M) :
    (CriticalInequalitySet n σ H x).Nonempty := by
  obtain ⟨δ, hδ_pos, hδ_CI⟩ := critical_radius_exists_of_complexity_bound hσ hM hbound
  exact ⟨δ, hδ_pos, hδ_CI⟩

end LeastSquares
