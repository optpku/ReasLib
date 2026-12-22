/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Parabolic.RicciLinearization.ResidualCoefficient.Decomposition
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Perturbation.GramDifference

/-!
# Evaluating a difference of metrics

The tensor difference relative to a background metric represents the pointwise
difference of the two inner products. Symmetrization leaves this value unchanged.
-/

open Bundle Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.Analysis.Spectral

open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Spectral.MetricRealization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [T2Space M]

/-- Evaluation of the bilinear form associated to a metric difference. -/
theorem smoothCcTensorBilinForm_metricDifferenceCcTensor (q h : SmoothRiemannianMetric I M)
    (x : M) (v w : TangentSpace I x) :
    smoothCcTensorBilinForm (I := I) q
        (metricDifferenceCcTensor (I := I) (M := M) q h) x v w =
      h.inner x v w - q.inner x v w := by
  unfold metricDifferenceCcTensor
  rw [ccTensorBilin_sub, metricCcTensor_apply, metricCcTensor_apply]

/-- Symmetrizing the bilinear form preserves the difference of the inner products. -/
theorem metricDifference_symVal (q h : SmoothRiemannianMetric I M)
    (x : M) (v w : TangentSpace I x) :
    ccTensorBilinSymm (I := I) q
        (metricDifferenceCcTensor (I := I) (M := M) q h) x v w =
      h.inner x v w - q.inner x v w := by
  rw [ccTensorBilinSymm_apply, smoothCcTensorBilinForm_metricDifferenceCcTensor,
    smoothCcTensorBilinForm_metricDifferenceCcTensor,
    h.symm x v w, q.symm x v w]
  ring

end DifferentialGeometry.Analysis.Spectral
