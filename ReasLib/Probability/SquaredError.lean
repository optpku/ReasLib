/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Notation

/-!
# Expected squared error for Euclidean estimators

`minimumVarianceLinearObjective` is the expected squared Euclidean distance
between an estimate and the target random vector. The defining formula applies
to any pair of Euclidean-valued functions and supplies the objective for
minimum-variance linear estimation.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems*, Chapter 4.
-/

public section

noncomputable section

open scoped ProbabilityTheory

namespace ProbabilityTheory

universe u v

variable {Ω : Type u} [MeasurableSpace Ω]
variable {n : Type v} [Fintype n]

/-- The minimum-variance linear objective `μ[fun ω ↦ ‖Xhat ω - X ω‖ ^ 2]`. -/
@[expose]
def minimumVarianceLinearObjective (μ : MeasureTheory.Measure Ω)
    (X : Ω → EuclideanSpace ℝ n) (Xhat : Ω → EuclideanSpace ℝ n) : ℝ :=
  μ[fun ω ↦ ‖Xhat ω - X ω‖ ^ 2]

/-- The defining formula for `minimumVarianceLinearObjective`. -/
theorem minimumVarianceLinearObjective_def (μ : MeasureTheory.Measure Ω)
    (X : Ω → EuclideanSpace ℝ n) (Xhat : Ω → EuclideanSpace ℝ n) :
    minimumVarianceLinearObjective μ X Xhat = μ[fun ω ↦ ‖Xhat ω - X ω‖ ^ 2] := rfl

end ProbabilityTheory
