/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Analysis.Distribution.BoundedVariation.Normed

/-!
# Vogel's Theorem 8.15, normed-space structure

On any open Euclidean domain `Ω`, the additive and real scalar operations on
`BV(Ω)` come from `L¹(Ω)`. The norm is the sum of the `L¹(Ω)` norm and the
real value of the finite distributional total variation.
-/

public section

noncomputable section

namespace VariationalRegularization

/- vogel | Chap08.Theorem_8_15 | ComputationalMethodsInverseProblems_Vogel_2002.Chap08.Theorem_8_15.Normed -/
#check (_root_.VariationalRegularization.instNormedSpaceBV :
  ∀ {d : ℕ} {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}, NormedSpace ℝ (BV(Ω)))

#check (_root_.VariationalRegularization.instNormedAddCommGroupBV :
  ∀ {d : ℕ} {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}, NormedAddCommGroup (BV(Ω)))

#check (_root_.VariationalRegularization.instAddCommGroupBV :
  ∀ {d : ℕ} {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}, AddCommGroup (BV(Ω)))

#check (_root_.VariationalRegularization.instModuleBV :
  ∀ {d : ℕ} {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}, Module ℝ (BV(Ω)))

#check (_root_.VariationalRegularization.BV.norm_eq_normToL1_add_lpTotalVariation :
  ∀ {d : ℕ} {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))} (u : BV(Ω)),
    ‖u‖ = ‖u.toL1‖ + (VariationalRegularization.totalVariation u.toL1).toReal)

variable {d : ℕ} {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}

/-- Pairing against a fixed admissible divergence gives a continuous real linear functional
on `L¹(Ω)`. -/
def totalVariationPairingCLM (v : AdmissibleTestField Ω) :
    MeasureTheory.Lp ℝ 1 (domainMeasure Ω) →L[ℝ] ℝ :=
  _root_.VariationalRegularization.admissibleDivergencePairingL1CLM v

/-- The continuous linear functional evaluates to the signed divergence pairing. -/
theorem totalVariationPairingCLM_apply
    (v : AdmissibleTestField Ω) (f : MeasureTheory.Lp ℝ 1 (domainMeasure Ω)) :
    totalVariationPairingCLM v f = admissibleDivergencePairing f v :=
  _root_.VariationalRegularization.admissibleDivergencePairingL1CLM_apply v f

/-- The extended-real total variation of an `L¹(Ω)` function is nonnegative. -/
theorem lpTotalVariationNonneg (f : MeasureTheory.Lp ℝ 1 (domainMeasure Ω)) :
    (0 : EReal) ≤ VariationalRegularization.totalVariation f :=
  _root_.VariationalRegularization.totalVariation_nonneg f

/-- The extended-real total variation is subadditive on `L¹(Ω)`. -/
theorem lpTotalVariationAddLe (f g : MeasureTheory.Lp ℝ 1 (domainMeasure Ω)) :
    VariationalRegularization.totalVariation (f + g) ≤
      VariationalRegularization.totalVariation f + VariationalRegularization.totalVariation g :=
  _root_.VariationalRegularization.totalVariation_add_le f g

/-- Real scaling increases extended-real total variation by at most the scalar norm. -/
theorem lpTotalVariationSmulLe (a : ℝ) (f : MeasureTheory.Lp ℝ 1 (domainMeasure Ω)) :
    VariationalRegularization.totalVariation (a • f) ≤
      (((‖a‖ : ℝ) : EReal) * VariationalRegularization.totalVariation f) :=
  _root_.VariationalRegularization.totalVariation_smul_le a f

namespace AdmissibleTestField

/-- The pointwise negative of an admissible test field is admissible. -/
def neg (v : AdmissibleTestField Ω) : AdmissibleTestField Ω :=
  _root_.VariationalRegularization.AdmissibleTestField.negate v

/-- The underlying test function of the negated field is the negative of the original one. -/
@[simp]
theorem neg_toTestFunction (v : AdmissibleTestField Ω) :
    v.neg.toTestFunction = -v.toTestFunction :=
  _root_.VariationalRegularization.AdmissibleTestField.negate_toTestFunction v

end AdmissibleTestField

namespace BV

/-- The real-valued total variation is subadditive on `BV(Ω)`. -/
theorem lpTotalVariationToReal_add_le (u v : BV(Ω)) :
    (VariationalRegularization.totalVariation (u + v).toL1).toReal ≤
      (VariationalRegularization.totalVariation u.toL1).toReal +
        (VariationalRegularization.totalVariation v.toL1).toReal :=
  _root_.VariationalRegularization.BV.totalVariation_toReal_add_le u v

/-- Real scalar multiplication scales the real-valued total variation on `BV(Ω)` by the
absolute value of the scalar. -/
theorem lpTotalVariationToReal_smul (a : ℝ) (u : BV(Ω)) :
    (VariationalRegularization.totalVariation (a • u.toL1)).toReal =
      ‖a‖ * (VariationalRegularization.totalVariation u.toL1).toReal :=
  _root_.VariationalRegularization.BV.totalVariation_toReal_smul a u

end BV

end VariationalRegularization
