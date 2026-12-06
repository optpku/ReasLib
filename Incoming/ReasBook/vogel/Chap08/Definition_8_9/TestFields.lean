/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.MeasureTheory.Measure.EuclideanDomain
public import ReasLib.Analysis.Distribution.AdmissibleTestField
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-!
# Restricted volume and admissible test fields

On an open domain `Ω ⊆ ℝ^d`, the domain measure is Euclidean Hausdorff measure
restricted to `Ω`. An admissible test field is an ambient `C¹` vector field
with compact topological support contained in `Ω` and norm at most one on
`Ω`. A bundled test function satisfying this bound gives an admissible
field, and the zero field satisfies the bound.
-/

namespace VariationalRegularization

/- vogel | Chap08.Definition_8_9 | ComputationalMethodsInverseProblems_Vogel_2002.Chap08.Definition_8_9.TestFields -/
#check (@_root_.VariationalRegularization.AdmissibleTestField :
  ∀ {d : ℕ}, TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)) → Type)

#check (@_root_.VariationalRegularization.domainMeasure :
  ∀ {d : ℕ}, TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)) →
    MeasureTheory.Measure (EuclideanSpace ℝ (Fin d)))

#check (@_root_.VariationalRegularization.domainMeasure_def :
  ∀ {d : ℕ} (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))),
    domainMeasure Ω =
      (MeasureTheory.Measure.euclideanHausdorffMeasure d :
          MeasureTheory.Measure (EuclideanSpace ℝ (Fin d))).restrict
        (Ω : Set (EuclideanSpace ℝ (Fin d))))

#check (@_root_.VariationalRegularization.AdmissibleTestField.ofTestFunction :
  ∀ {d : ℕ} {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (v : TestFunction Ω (EuclideanSpace ℝ (Fin d)) 1)
    (_h_norm : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖v x‖ ≤ 1),
    AdmissibleTestField Ω)

#check (@_root_.VariationalRegularization.AdmissibleTestField.ofTestFunction_toTestFunction :
  ∀ {d : ℕ} {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (v : TestFunction Ω (EuclideanSpace ℝ (Fin d)) 1)
    (h_norm : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖v x‖ ≤ 1),
    (AdmissibleTestField.ofTestFunction v h_norm).toTestFunction = v)

#check (@_root_.VariationalRegularization.AdmissibleTestField.spec :
  ∀ {d : ℕ} {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (v : AdmissibleTestField Ω),
    ContDiff ℝ 1 v.toTestFunction ∧
      HasCompactSupport v.toTestFunction ∧
      tsupport v.toTestFunction ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d))) ∧
      (∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖v.toTestFunction x‖ ≤ 1))

#check (@_root_.VariationalRegularization.AdmissibleTestField.zero_norm_le_one :
  ∀ {d : ℕ} {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))},
    ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))),
      ‖(0 : TestFunction Ω (EuclideanSpace ℝ (Fin d)) 1) x‖ ≤ 1)

#check (@_root_.VariationalRegularization.AdmissibleTestField.zero :
  ∀ {d : ℕ} (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))),
    AdmissibleTestField Ω)

#check (@_root_.VariationalRegularization.AdmissibleTestField.zero_toTestFunction :
  ∀ {d : ℕ} (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))),
    (AdmissibleTestField.zero Ω).toTestFunction = 0)

end VariationalRegularization
