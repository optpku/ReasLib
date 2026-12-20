/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Embedding.SmoothCompactSupportDense
import ReasLib.Geometry.DifferentialGeometry.Analysis.Integration.L2.Hilbert.DenseSubset
open DifferentialGeometry.Analysis.Sobolev.IntrinsicSobolev.SmoothCcTensorHs
open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Bundle
open scoped Manifold Topology ContDiff

namespace DifferentialGeometry.Analysis.Spectral

open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Integral.L2

variable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

theorem ccToHs_injective (g : SmoothRiemannianMetric I M) (s : ℕ) (σ : ℝ) :
    Function.Injective (ccTensorToHs (I := I) (M := M) g s σ) := by
  intro S T hST
  apply SmoothCcTensor.smoothCcTensor_eq_of_toL2_eq S T
  refine tensorL2_ext_of_tensorL2Coeff
    (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 s) fun i => ?_
  simpa only [ccTensorToHs_coeff] using congrArg (fun u => u.coeff i) hST

end DifferentialGeometry.Analysis.Spectral

end
