/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Basic.Real.Basic

/-!
# A scalar big-M formulation of a fixed charge

The inequality `y ≤ M * x` links nonnegative usage `y` to a binary activation
variable `x`. A feasible activation exists exactly for usage in `[0, M]`.
Minimizing over the activation variable yields zero cost at zero usage and
the fixed charge plus the variable cost at positive usage.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 2.10.
-/

public section

noncomputable section

/-- A scalar fixed-charge big-`M` formulation with nonnegative costs and a positive upper bound. -/
structure FixedChargeBigM where
  fixedCost : ℝ
  variableCost : ℝ
  upperBound : ℝ
  fixedCost_nonneg : 0 ≤ fixedCost
  variableCost_nonneg : 0 ≤ variableCost
  upperBound_pos : 0 < upperBound

namespace FixedChargeBigM

/-- Construct a scalar fixed-charge big-`M` formulation from its costs, bound, and assumptions. -/
def ofData (fixedCost variableCost upperBound : ℝ) (h_fixedCost_nonneg : 0 ≤ fixedCost)
    (h_variableCost_nonneg : 0 ≤ variableCost) (h_upperBound_pos : 0 < upperBound) : FixedChargeBigM :=
  { fixedCost := fixedCost, variableCost := variableCost, upperBound := upperBound
    fixedCost_nonneg := h_fixedCost_nonneg, variableCost_nonneg := h_variableCost_nonneg
    upperBound_pos := h_upperBound_pos }

/-- The feasible scalar pairs satisfy nonnegative usage, a big-`M` bound, and binary activation. -/
def feasible (P : FixedChargeBigM) (x y : ℝ) : Prop :=
  0 ≤ y ∧ y ≤ P.upperBound * x ∧ (x = 0 ∨ x = 1)

/-- Membership in `P.feasible x y` unfolds to its three defining constraints. -/
theorem feasible_iff (P : FixedChargeBigM) {x y : ℝ} :
    P.feasible x y ↔ 0 ≤ y ∧ y ≤ P.upperBound * x ∧ (x = 0 ∨ x = 1) := by rfl

/-- The linear fixed-charge objective at a candidate activation and usage pair. -/
def objectiveValue (P : FixedChargeBigM) (x y : ℝ) : ℝ := P.fixedCost * x + P.variableCost * y

/-- Unfolding equation for the linear fixed-charge objective. -/
theorem objectiveValue_def (P : FixedChargeBigM) (x y : ℝ) :
    P.objectiveValue x y = P.fixedCost * x + P.variableCost * y := by rfl

/-- The piecewise modeled cost, charging the fixed cost exactly for positive usage. -/
def modeledCost (P : FixedChargeBigM) (y : ℝ) : ℝ :=
  if y = 0 then 0 else P.fixedCost + P.variableCost * y

/-- The modeled cost at zero usage is zero. -/
theorem modeledCost_zero (P : FixedChargeBigM) : P.modeledCost 0 = 0 := by simp [modeledCost]

/-- For positive usage, the modeled cost is fixed plus variable cost. -/
theorem modeledCost_pos (P : FixedChargeBigM) {y : ℝ} (hy : 0 < y) :
    P.modeledCost y = P.fixedCost + P.variableCost * y := by simp [modeledCost, hy.ne']

/-- A usage level admits a feasible binary activation exactly when it is nonnegative and at most
`P.upperBound`. -/
theorem exists_feasible_iff (P : FixedChargeBigM) {y : ℝ} :
    (∃ x, P.feasible x y) ↔ 0 ≤ y ∧ y ≤ P.upperBound := by
  constructor
  · rintro ⟨x, hx⟩
    rcases P.feasible_iff.mp hx with ⟨hy_nonneg, hy_bigM, hx_binary⟩
    constructor
    · exact hy_nonneg
    · rcases hx_binary with rfl | rfl
      · have hy_eq_zero : y = 0 := by
          have hy_le_zero : y ≤ 0 := by simpa using hy_bigM
          exact le_antisymm hy_le_zero hy_nonneg
        rw [hy_eq_zero]
        exact le_of_lt P.upperBound_pos
      · simpa using hy_bigM
  · rintro ⟨hy_nonneg, hy_le⟩
    refine ⟨1, ?_⟩
    rw [P.feasible_iff]
    exact ⟨hy_nonneg, by simpa using hy_le, Or.inr rfl⟩

/-- Positive usage forces the binary activation variable of a feasible pair to equal one. -/
theorem positive_usage_forces_activation (P : FixedChargeBigM) {x y : ℝ}
    (hxy : P.feasible x y) (hy : 0 < y) : x = 1 := by
  rcases P.feasible_iff.mp hxy with ⟨_, hy_bigM, hx_binary⟩
  rcases hx_binary with rfl | rfl
  · have hy_le_zero : y ≤ 0 := by simpa using hy_bigM
    exact False.elim ((not_lt_of_ge hy_le_zero) hy)
  · rfl

/-- On positive feasible usage, the linear objective equals the modeled cost. -/
theorem objectiveValue_eq_modeledCost_of_pos (P : FixedChargeBigM) {x y : ℝ}
    (hxy : P.feasible x y) (hy : 0 < y) : P.objectiveValue x y = P.modeledCost y := by
  calc
    P.objectiveValue x y = P.fixedCost * x + P.variableCost * y := P.objectiveValue_def x y
    _ = P.fixedCost * 1 + P.variableCost * y := by rw [P.positive_usage_forces_activation hxy hy]
    _ = P.fixedCost + P.variableCost * y := by simp
    _ = P.modeledCost y := by rw [P.modeledCost_pos hy]

/-- Every feasible pair has modeled cost at most its linear objective value. -/
theorem modeledCost_le_objectiveValue_of_feasible (P : FixedChargeBigM) {x y : ℝ}
    (hxy : P.feasible x y) : P.modeledCost y ≤ P.objectiveValue x y := by
  by_cases hy_zero : y = 0
  · rw [hy_zero, P.modeledCost_zero]
    rcases P.feasible_iff.mp hxy with ⟨_, _, hx_binary⟩
    rcases hx_binary with rfl | rfl
    · rw [P.objectiveValue_def]; simp
    · rw [P.objectiveValue_def]; simpa using P.fixedCost_nonneg
  · have hy_nonneg : 0 ≤ y := (P.feasible_iff.mp hxy).1
    have hy_pos : 0 < y := by
      have hy_ne : 0 ≠ y := by intro h0; exact hy_zero h0.symm
      exact lt_of_le_of_ne hy_nonneg hy_ne
    rw [P.objectiveValue_eq_modeledCost_of_pos hxy hy_pos]

/-- Every admissible usage level has a feasible activation attaining its modeled cost. -/
theorem exists_activation_eq_modeledCost (P : FixedChargeBigM) {y : ℝ}
    (hy_nonneg : 0 ≤ y) (hy_le : y ≤ P.upperBound) :
    ∃ x, P.feasible x y ∧ P.objectiveValue x y = P.modeledCost y := by
  by_cases hy_zero : y = 0
  · refine ⟨0, ?_⟩
    refine ⟨?_, ?_⟩
    · rw [P.feasible_iff]
      exact ⟨by simpa [hy_zero], by simpa [hy_zero], Or.inl rfl⟩
    · rw [hy_zero, P.objectiveValue_def, P.modeledCost_zero]
      simp
  · have hy_pos : 0 < y := by
      have hy_ne : 0 ≠ y := by intro h0; exact hy_zero h0.symm
      exact lt_of_le_of_ne hy_nonneg hy_ne
    have hfeasible : P.feasible 1 y := by
      rw [P.feasible_iff]
      exact ⟨hy_nonneg, by simpa using hy_le, Or.inr rfl⟩
    exact ⟨1, hfeasible, P.objectiveValue_eq_modeledCost_of_pos hfeasible hy_pos⟩

end FixedChargeBigM
