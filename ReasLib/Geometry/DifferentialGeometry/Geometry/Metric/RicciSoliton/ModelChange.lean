/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Metric.RicciSoliton.Normalized
import ReasLib.Geometry.DifferentialGeometry.Geometry.Metric.PullbackCompleteness
import ReasLib.Geometry.DifferentialGeometry.Geometry.Curvature.ModelChange
import ReasLib.Geometry.DifferentialGeometry.Geometry.Operator.ModelChange

set_option autoImplicit false

noncomputable section

open Bundle Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry

open Curvature Operator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [T2Space M]

/-- Changing the model space along a continuous linear equivalence preserves a
normalized gradient Ricci soliton, with its potential transported along the same map. -/
theorem normalizedGradientRicciSoliton.transContinuousLinearEquiv
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (h : normalizedGradientRicciSoliton (I := I) g f)
    (L : E ≃L[ℝ] F) :
    normalizedGradientRicciSoliton (g.transContinuousLinearEquiv L)
      (f.comp (ContinuousLinearEquiv.toTransContinuousLinearEquiv I M L).symm.toContMDiffMap) := by
  let Phi := (ContinuousLinearEquiv.toTransContinuousLinearEquiv (n := ∞) I M L).symm
  refine ⟨RiemannianMetricComplete.pullbackCross g Phi h.1,
    gradientRicciSoliton_pullbackCross h.2.1 Phi, ?_⟩
  intro x
  change metricScalarAt (g.transContinuousLinearEquiv L) x +
    normGradSqFun (g.transContinuousLinearEquiv L) f x = f x
  rw [metricScalarAt_transContinuousLinearEquiv,
    normGradSqFun_transContinuousLinearEquiv g L f x (f.contMDiff.mdifferentiableAt (by simp))]
  exact h.2.2 x

end DifferentialGeometry.Geometry

end
