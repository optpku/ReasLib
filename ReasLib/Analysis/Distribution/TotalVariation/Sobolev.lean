/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, ReasBook, Yifan Bai, Wanli Ma, Zichen Wang
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Distribution.TotalVariation.Basic
public import ReasLib.Analysis.Sobolev.W11

import ReasLib.Analysis.Distribution.AdmissiblePairing

/-!
# Total variation of Sobolev functions

On an open Euclidean domain, the total variation of a `W¹,¹` function equals
the integral of the norm of its weak gradient.
-/

public section

namespace VariationalRegularization

variable {d : ℕ}

namespace W11

/-- Every admissible divergence pairing of a `W¹,¹(Ω)` element is bounded above
by the integral of the norm of its weak gradient. -/
theorem pairing_le_integralNormWeakGradient
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (f : W¹,¹(Ω)) (v : AdmissibleTestField Ω) :
    admissibleDivergencePairing f.toL1 v ≤ f.integralNormWeakGradient := by
  rw [f.pairing_eq_neg_integral_inner, f.integralNormWeakGradient_def]
  exact integral_neg_inner_le_integral_norm
    (MeasureTheory.memLp_one_iff_integrable.mp (MeasureTheory.Lp.memLp f.weakGradient)) v

/-- For every `ε > 0`, there is an admissible test field whose divergence pairing
with `f.toL1` lies within `ε` of the weak-gradient norm integral. -/
theorem exists_pairing_ge_integralNorm_sub
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (f : W¹,¹(Ω)) {ε : ℝ} (hε : 0 < ε) :
    ∃ v : AdmissibleTestField Ω,
      f.integralNormWeakGradient ≤ admissibleDivergencePairing f.toL1 v + ε := by
  have hgInt : MeasureTheory.Integrable f.weakGradient (domainMeasure Ω) :=
    MeasureTheory.memLp_one_iff_integrable.mp (MeasureTheory.Lp.memLp f.weakGradient)
  obtain ⟨v, hv⟩ := exists_admissible_integral_norm_le f.weakGradient hgInt hε
  exact ⟨v, by rwa [f.integralNormWeakGradient_def, f.pairing_eq_neg_integral_inner]⟩

/-- The weak-gradient norm integral is bounded above by the total variation of `f.toL1`. -/
private lemma integralNormWeakGradient_le_totalVariation
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (f : W¹,¹(Ω)) :
    (f.integralNormWeakGradient : EReal) ≤ totalVariation f.toL1 := by
  have hTV_le :
      totalVariation f.toL1 ≤ (f.integralNormWeakGradient : EReal) := by
    -- The already proved upper-bound half shows that `TV` is finite.
    refine totalVariation_le_of_forall_admissibleDivergencePairing_le f.toL1 ?_
    intro v
    exact_mod_cast pairing_le_integralNormWeakGradient f v
  have hTV_ne_top : totalVariation f.toL1 ≠ ⊤ := by
    exact ne_of_lt <| lt_of_le_of_lt hTV_le (by simp)
  have hpair_zero :
      admissibleDivergencePairing f.toL1 (AdmissibleTestField.zero Ω) = 0 := by
    -- The zero admissible field has zero divergence, so its pairing vanishes.
    have hdiv_zero :
        admissibleDivergence (AdmissibleTestField.zero Ω) = 0 := by
      funext x
      exact AdmissibleTestField.divergence_zero (Ω := Ω) x
    rw [admissibleDivergencePairing_def, hdiv_zero]
    simp
  have hTV_ne_bot : totalVariation f.toL1 ≠ ⊥ := by
    -- The supremum defining total variation dominates the zero admissible field.
    have hzero_le : (0 : EReal) ≤ totalVariation f.toL1 := by
      simpa [hpair_zero] using
        admissibleDivergencePairing_le_totalVariation f.toL1 (AdmissibleTestField.zero Ω)
    exact ne_of_gt <| lt_of_lt_of_le (by simp) hzero_le
  have hreal :
      f.integralNormWeakGradient ≤ (totalVariation f.toL1).toReal := by
    -- Every ε-sharp admissible field gives a real upper bound by the total-variation supremum.
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨v, hv⟩ := exists_pairing_ge_integralNorm_sub f hε
    have hpair_le_real :
        admissibleDivergencePairing f.toL1 v ≤ (totalVariation f.toL1).toReal := by
      exact EReal.coe_le_coe_iff.mp <|
        (admissibleDivergencePairing_le_totalVariation f.toL1 v).trans
          (EReal.le_coe_toReal hTV_ne_top)
    linarith
  exact (EReal.coe_le_coe_iff.2 hreal).trans (EReal.coe_toReal_le hTV_ne_bot)

/-- The total variation of the underlying `L¹(Ω)` function of `f : W¹,¹(Ω)`
equals its weak-gradient norm integral embedded in `EReal`. -/
theorem totalVariation_eq_integralNormWeakGradient
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (f : W¹,¹(Ω)) :
    totalVariation f.toL1 = (f.integralNormWeakGradient : EReal) := by
  apply le_antisymm
  · -- Bound every admissible divergence pairing by the weak-gradient norm integral.
    refine totalVariation_le_of_forall_admissibleDivergencePairing_le f.toL1 ?_
    intro v
    exact_mod_cast pairing_le_integralNormWeakGradient f v
  · -- The reverse inequality is the remaining almost-attainment step.
    exact integralNormWeakGradient_le_totalVariation f

/-- For `f : W¹,¹(Ω)`, the total variation of `f.toL1` equals the real integral
of the norm of the weak gradient, embedded in `EReal`. -/
theorem totalVariation_eq_integral_norm
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (f : W¹,¹(Ω)) :
    totalVariation f.toL1 =
      ((∫ x, ‖f.weakGradient x‖ ∂domainMeasure Ω : ℝ) : EReal) := by
  simpa [W11.integralNormWeakGradient_def] using totalVariation_eq_integralNormWeakGradient f

/-- The real value of the total variation of `f.toL1` is the integral of the
norm of its weak gradient. -/
theorem totalVariation_toReal_eq_integral_norm
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (f : W¹,¹(Ω)) :
    (totalVariation f.toL1).toReal = ∫ x, ‖f.weakGradient x‖ ∂domainMeasure Ω := by
  simpa [W11.integralNormWeakGradient_def] using
    congrArg EReal.toReal (totalVariation_eq_integralNormWeakGradient f)

end W11

end VariationalRegularization
