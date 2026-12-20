/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Embedding.SmoothCompactSupportDense

open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Analysis.Spectral

open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
  [T2Space M] [SigmaCompactSpace M]

theorem tensorHsToL2_ccTensorToHs (g : SmoothRiemannianMetric I M)
    (s : ℕ) {σ : ℝ} (hσ : 0 ≤ σ) (S : SmoothCcTensor g 0 s) :
    tensorHsToL2 (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 s) hσ
      (ccTensorToHs (I := I) (M := M) g s σ S) = SmoothCcTensor.toL2 S := by
  apply (tensorResolventHilbertEigenbasisSigma (I := I) (M := M)
    (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 s)).repr.injective
  ext i
  change tensorL2Coeff _ (tensorHsToL2 _ hσ (ccTensorToHs g s σ S)) i = _
  rw [tensorHsToL2_tensorL2Coeff, ccTensorToHs_coeff]
  rfl

end DifferentialGeometry.Analysis.Spectral
