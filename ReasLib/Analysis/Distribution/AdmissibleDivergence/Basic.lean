/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, ReasBook, ReasBook Team, Yifan Bai, Wanli Ma, Zichen Wang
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

end VariationalRegularization
