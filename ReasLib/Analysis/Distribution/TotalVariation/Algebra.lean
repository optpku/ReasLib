/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, ReasBook, Yifan Bai, Wanli Ma, Zichen Wang
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.EReal.Basic
public import ReasLib.Analysis.Distribution.DivergencePairing
public import ReasLib.Analysis.Distribution.TotalVariation.Basic

/-!
# Algebraic laws of distributional total variation

The extended-real distributional total variation on `L¹(Ω)` is nonnegative,
vanishes at zero, is subadditive and invariant under negation, and is bounded
under real scaling by the absolute value of the scalar times the original variation.
-/

public section

noncomputable section

namespace VariationalRegularization

variable {d : ℕ}

/-- The total variation is nonnegative. -/
lemma totalVariation_nonneg
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (f : MeasureTheory.Lp ℝ 1 (domainMeasure Ω)) :
    (0 : EReal) ≤ totalVariation f := by
  -- The zero admissible field contributes the value `0` to the defining supremum.
  rw [totalVariation_def]
  refine le_sSup ?_
  refine ⟨AdmissibleTestField.zero Ω, by
    simp [admissibleDivergencePairing_def, AdmissibleTestField.divergence_zero]⟩

/-- The raw total variation of the zero function is zero. -/
theorem totalVariation_zero
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))} :
    VariationalRegularization.totalVariation (0 : MeasureTheory.Lp ℝ 1 (domainMeasure Ω)) = 0 := by
  -- Bound the supremum above by `0`, then combine with nonnegativity.
  apply le_antisymm
  · refine totalVariation_le_of_forall_admissibleDivergencePairing_le (0 : MeasureTheory.Lp ℝ 1 (domainMeasure Ω)) ?_
    intro v
    have hpair : admissibleDivergencePairing (0 : MeasureTheory.Lp ℝ 1 (domainMeasure Ω)) v = 0 := by
      rw [admissibleDivergencePairing_def]
      calc
        ∫ x, ((0 : MeasureTheory.Lp ℝ 1 (domainMeasure Ω)) x) * admissibleDivergence v x ∂domainMeasure Ω
            = ∫ x, (0 : ℝ) ∂domainMeasure Ω := by
                refine MeasureTheory.integral_congr_ae ?_
                filter_upwards
                  [MeasureTheory.Lp.coeFn_zero (E := ℝ) (p := (1 : ENNReal))
                    (μ := domainMeasure Ω)] with x hx
                rw [hx, Pi.zero_apply]
                simp
        _ = 0 := by simp
    simp [hpair]
  · exact totalVariation_nonneg (0 : MeasureTheory.Lp ℝ 1 (domainMeasure Ω))

/-- The raw total variation is subadditive on `L¹(Ω)`. -/
theorem totalVariation_add_le
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (f g : MeasureTheory.Lp ℝ 1 (domainMeasure Ω)) :
    VariationalRegularization.totalVariation (f + g) ≤
      VariationalRegularization.totalVariation f + VariationalRegularization.totalVariation g := by
  -- Compare each admissible pairing with the sum of its two raw total-variation bounds.
  refine totalVariation_le_of_forall_admissibleDivergencePairing_le (f + g) ?_
  intro v
  calc
    (admissibleDivergencePairing (f + g) v : EReal)
        = (admissibleDivergencePairing f v : EReal) +
            (admissibleDivergencePairing g v : EReal) := by
              rw [← admissibleDivergencePairingL1CLM_apply (Ω := Ω) v (f + g), map_add,
                admissibleDivergencePairingL1CLM_apply, admissibleDivergencePairingL1CLM_apply,
                EReal.coe_add]
    _ ≤ VariationalRegularization.totalVariation f + VariationalRegularization.totalVariation g :=
      add_le_add
        (admissibleDivergencePairing_le_totalVariation f v)
        (admissibleDivergencePairing_le_totalVariation g v)

/-- The raw total variation is invariant under negation. -/
theorem totalVariation_neg
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (f : MeasureTheory.Lp ℝ 1 (domainMeasure Ω)) :
    VariationalRegularization.totalVariation (-f) = VariationalRegularization.totalVariation f := by
  apply le_antisymm
  · refine totalVariation_le_of_forall_admissibleDivergencePairing_le (-f) ?_
    intro v
    rw [admissibleDivergencePairing_neg_left]
    exact admissibleDivergencePairing_le_totalVariation f v.negate
  · refine totalVariation_le_of_forall_admissibleDivergencePairing_le f ?_
    intro v
    calc
      (admissibleDivergencePairing f v : EReal) =
          (admissibleDivergencePairing (-f) v.negate : EReal) := by
        rw [← admissibleDivergencePairing_neg_left (-f) v, neg_neg]
      _ ≤ totalVariation (-f) :=
        admissibleDivergencePairing_le_totalVariation (-f) v.negate

/-- Real scaling increases the raw total variation by at most
the scalar norm. -/
theorem totalVariation_smul_le
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (a : ℝ)
    (f : MeasureTheory.Lp ℝ 1 (domainMeasure Ω)) :
    VariationalRegularization.totalVariation (a • f) ≤
      (((‖a‖ : ℝ) : EReal) * VariationalRegularization.totalVariation f) := by
  by_cases ha_zero : a = 0
  · -- The zero scalar collapses the raw total variation to zero.
    subst ha_zero
    simp [totalVariation_zero]
  by_cases ha_nonneg : 0 ≤ a
  · -- In the nonnegative case, factor the scalar directly through the pairing CLM.
    refine totalVariation_le_of_forall_admissibleDivergencePairing_le (a • f) ?_
    intro v
    calc
      (admissibleDivergencePairing (a • f) v : EReal)
          = (a : EReal) * (admissibleDivergencePairing f v : EReal) := by
              rw [← admissibleDivergencePairingL1CLM_apply (Ω := Ω) v (a • f), map_smul,
                admissibleDivergencePairingL1CLM_apply, smul_eq_mul, EReal.coe_mul]
      _ ≤ (a : EReal) * VariationalRegularization.totalVariation f := by
            exact mul_le_mul_of_nonneg_left
              (admissibleDivergencePairing_le_totalVariation f v) (by exact_mod_cast ha_nonneg)
      _ = (((‖a‖ : ℝ) : EReal) * VariationalRegularization.totalVariation f) := by
            simp [Real.norm_of_nonneg ha_nonneg]
  · -- For negative scalars, move the sign into the admissible field and reuse the positive case.
    have ha_lt : a < 0 := lt_of_not_ge ha_nonneg
    refine totalVariation_le_of_forall_admissibleDivergencePairing_le (a • f) ?_
    intro v
    calc
      (admissibleDivergencePairing (a • f) v : EReal)
          = ((-a : ℝ) : EReal) * (admissibleDivergencePairing f v.negate : EReal) := by
              rw [show a • f = (-a) • (-f) by simp]
              rw [← admissibleDivergencePairingL1CLM_apply (Ω := Ω) v ((-a) • (-f)), map_smul,
                admissibleDivergencePairingL1CLM_apply, smul_eq_mul, EReal.coe_mul,
                admissibleDivergencePairing_neg_left]
      _ ≤ ((-a : ℝ) : EReal) * VariationalRegularization.totalVariation f := by
            exact mul_le_mul_of_nonneg_left
              (admissibleDivergencePairing_le_totalVariation f v.negate)
              (by exact_mod_cast le_of_lt (neg_pos.mpr ha_lt))
      _ = (((‖a‖ : ℝ) : EReal) * VariationalRegularization.totalVariation f) := by
            simp [Real.norm_of_nonpos (le_of_lt ha_lt)]

end VariationalRegularization
