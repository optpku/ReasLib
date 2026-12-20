/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, ReasBook, ReasBook Team, Yifan Bai, Wanli Ma, Zichen Wang
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import ReasLib.Analysis.Distribution.AdmissibleDivergence.Basic
public import ReasLib.MeasureTheory.Measure.EuclideanDomain

/-!
# Integral divergence pairing

The pairing integrates the product of a real `L¹` function and the divergence
of an admissible test field against restricted Euclidean volume.
-/

public section

noncomputable section

namespace VariationalRegularization

variable {d : ℕ}

/-- The divergence pairing `∫_Ω f · div v` against an admissible test field. -/
@[expose]
def admissibleDivergencePairing
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (f : MeasureTheory.Lp ℝ 1 (domainMeasure Ω))
    (v : AdmissibleTestField Ω) : ℝ :=
  ∫ x, f x * admissibleDivergence v x ∂domainMeasure Ω

/-- The defining integral formula for `admissibleDivergencePairing`. -/
theorem admissibleDivergencePairing_def
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (f : MeasureTheory.Lp ℝ 1 (domainMeasure Ω))
    (v : AdmissibleTestField Ω) :
    admissibleDivergencePairing f v =
      ∫ x, f x * admissibleDivergence v x ∂domainMeasure Ω := rfl

end VariationalRegularization
