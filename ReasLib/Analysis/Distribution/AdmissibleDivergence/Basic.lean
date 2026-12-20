/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, ReasBook, ReasBook Team, Yifan Bai, Wanli Ma, Zichen Wang
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Distribution.AdmissibleTestField

/-!
# Coordinate divergence of admissible test fields

The divergence at an ambient point is the sum of the diagonal coordinates of
the Fréchet derivative of the field.
-/

public section

noncomputable section

namespace VariationalRegularization

open scoped BigOperators

variable {d : ℕ}

/-- The coordinate divergence of an admissible test field on `Ω`. -/
@[expose]
def admissibleDivergence
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (v : AdmissibleTestField Ω) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d, fderiv ℝ v.toTestFunction x (EuclideanSpace.single i (1 : ℝ)) i

/-- The defining coordinate formula for `admissibleDivergence`. -/
theorem admissibleDivergence_def
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (v : AdmissibleTestField Ω) (x : EuclideanSpace ℝ (Fin d)) :
    admissibleDivergence v x =
      ∑ i : Fin d, fderiv ℝ v.toTestFunction x (EuclideanSpace.single i (1 : ℝ)) i := rfl

/-- The divergence of a translated whole-space test field at `x` is its original divergence
at `x + a`. -/
lemma admissibleDivergence_translate
    (v : AdmissibleTestField (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))))
    (a x : EuclideanSpace ℝ (Fin d)) :
    admissibleDivergence (v.translate a) x = admissibleDivergence v (x + a) := by
  have hder := (v.toTestFunction.contDiff.differentiable one_ne_zero (x + a)).hasFDerivAt.comp x
    ((hasFDerivAt_id x).add_const a)
  have heq : fderiv ℝ (v.translate a).toTestFunction x =
      fderiv ℝ v.toTestFunction (x + a) := by
    rw [show (⇑(v.translate a).toTestFunction) = (fun x ↦ v.toTestFunction (x + a)) from
      funext (AdmissibleTestField.translate_apply v a)]
    simpa only [Function.comp_def, id_eq, ContinuousLinearMap.comp_id] using hder.fderiv
  simp only [admissibleDivergence_def, heq]

end VariationalRegularization
