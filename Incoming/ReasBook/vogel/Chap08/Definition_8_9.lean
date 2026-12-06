/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Analysis.Distribution.TotalVariation.Basic

/-!
# Distributional total variation on an open domain

The total variation of `f ∈ L¹(Ω)` is the extended-real supremum of the signed
divergence pairing `∫ x, f x * admissibleDivergence v x ∂domainMeasure Ω` over
ambient `C¹` vector fields `v` with compact support contained in `Ω` and
`‖v x‖ ≤ 1` for every `x ∈ Ω`. Each pairing is bounded by this supremum, which
equals any common upper bound attained by an admissible field.
-/

namespace VariationalRegularization

/- vogel | Chap08.Definition_8_9 | ComputationalMethodsInverseProblems_Vogel_2002.Chap08.Definition_8_9
Definition 8.9 gives the total variation by its defining supremum formula over
admissible divergence pairings.
-/
#check (@_root_.VariationalRegularization.totalVariation_def :
  ∀ {d : ℕ} {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (f : MeasureTheory.Lp ℝ 1 (domainMeasure Ω)),
    totalVariation f =
      sSup (Set.range fun v : AdmissibleTestField Ω ↦
        (admissibleDivergencePairing f v : EReal)))

#check (@_root_.VariationalRegularization.totalVariation :
  ∀ {d : ℕ} {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (f : MeasureTheory.Lp ℝ 1 (domainMeasure Ω)), EReal)

#check (@_root_.VariationalRegularization.admissibleDivergencePairing_le_totalVariation :
  ∀ {d : ℕ} {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (f : MeasureTheory.Lp ℝ 1 (domainMeasure Ω))
    (v : AdmissibleTestField Ω),
    (admissibleDivergencePairing f v : EReal) ≤ totalVariation f)

#check (@_root_.VariationalRegularization.totalVariation_le_of_forall_admissibleDivergencePairing_le :
  ∀ {d : ℕ} {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (f : MeasureTheory.Lp ℝ 1 (domainMeasure Ω))
    {a : EReal}
    (ha : ∀ v : AdmissibleTestField Ω, (admissibleDivergencePairing f v : EReal) ≤ a),
    totalVariation f ≤ a)

#check (@_root_.VariationalRegularization.totalVariation_eq_of_pairing_upper_bound_and_attained :
  ∀ {d : ℕ} {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (f : MeasureTheory.Lp ℝ 1 (domainMeasure Ω))
    {a : EReal}
    (hupper : ∀ v : AdmissibleTestField Ω, (admissibleDivergencePairing f v : EReal) ≤ a)
    (v : AdmissibleTestField Ω)
    (hsharp : (admissibleDivergencePairing f v : EReal) = a),
    totalVariation f = a)

end VariationalRegularization
