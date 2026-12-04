/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

module

public import ReasLib.Analysis.Convex.Subdifferential.SquareTransform
import Mathlib.Tactic.FieldSimp

/-!
# Progress identity for the relative-scale transform

For the half-square objective `f̂ = f² / 2`, the transformed subgradient
scales the updated squared dual norm by `f(xₖ)²`. If the metric update
multiplies the squared dual norm of the original subgradient by `1 - δ`
and the step parameter `a` satisfies the reciprocal norm relation, the
quadratic progress term equals `δ a f̂(xₖ)`.

## References

* Yurii Nesterov, *Lectures on Convex Optimization*, 2nd ed. (2018), Chapter 7.
-/

public section

open scoped RelativeScaleTransformNotation

universe u v

namespace QuasiNewton

/-- For a relative-scale transform, suppose the squared dual norm of the transformed subgradient
at the updated metric `GkNext` scales by `(f xk)^2`, and the metric update reduces the squared
dual norm of `gk` by the factor `1 - δ`. If `δ ≠ 1` and the old squared dual norm is
`δ / ((1 - δ) * a)`, the quadratic progress term equals `δ * a * f̂ xk`. -/
theorem relativeScale_progress_identity
    {X : Type u} [SMul ℝ X] {Metric : Type v} (dualNormSq : Metric → X → ℝ)
    {Gk GkNext : Metric} {f : X → ℝ} {xk gk : X} {a δ : ℝ}
    (hδ : δ ≠ 1)
    (htransformed_norm :
      dualNormSq GkNext (ĝ[f; xk] gk) =
        (f xk) ^ (2 : ℕ) * dualNormSq GkNext gk)
    (hmetric_update :
      dualNormSq GkNext gk = (1 - δ) * dualNormSq Gk gk)
    (hstep :
      dualNormSq Gk gk = δ / ((1 - δ) * a)) :
    (1 / 2 : ℝ) * a ^ (2 : ℕ) *
        dualNormSq GkNext (ĝ[f; xk] gk) =
      δ * a * f̂ xk := by
  rw [htransformed_norm, hmetric_update, hstep, relativeScaleTransformedObjective_apply]
  have hδ' : 1 - δ ≠ 0 := sub_ne_zero.mpr hδ.symm
  by_cases ha : a = 0
  · subst ha
    simp
  · field_simp [hδ', ha]

end QuasiNewton
