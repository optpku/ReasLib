/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Analysis.Distribution.DivergencePairing.Basic

/-!
# Divergence and its integral pairing

Coordinate divergence sums the diagonal derivatives of an admissible test
field. Its pairing with an `L¹` function integrates their product over the
open Euclidean domain.
-/

namespace VariationalRegularization

open scoped BigOperators

/- vogel | Chap08.Definition_8_9 | ComputationalMethodsInverseProblems_Vogel_2002.Chap08.Definition_8_9.Pairing -/
#check (@_root_.VariationalRegularization.admissibleDivergence :
  ∀ {d : ℕ} {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))},
    AdmissibleTestField Ω → EuclideanSpace ℝ (Fin d) → ℝ)

#check (@_root_.VariationalRegularization.admissibleDivergence_def :
  ∀ {d : ℕ} {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (v : AdmissibleTestField Ω) (x : EuclideanSpace ℝ (Fin d)),
    admissibleDivergence v x =
      ∑ i : Fin d, fderiv ℝ v.toTestFunction x (EuclideanSpace.single i (1 : ℝ)) i)

#check (@_root_.VariationalRegularization.admissibleDivergencePairing :
  ∀ {d : ℕ} {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))},
    MeasureTheory.Lp ℝ 1 (domainMeasure Ω) → AdmissibleTestField Ω → ℝ)

#check (@_root_.VariationalRegularization.admissibleDivergencePairing_def :
  ∀ {d : ℕ} {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (f : MeasureTheory.Lp ℝ 1 (domainMeasure Ω)) (v : AdmissibleTestField Ω),
    admissibleDivergencePairing f v =
      ∫ x, f x * admissibleDivergence v x ∂domainMeasure Ω)

end VariationalRegularization
