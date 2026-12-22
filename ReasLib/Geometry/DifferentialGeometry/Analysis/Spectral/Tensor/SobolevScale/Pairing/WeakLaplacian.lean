/-
Integration reference: https://github.com/qinz1yang/differential-geometry
Project repository: https://github.com/optpku/ReasLib
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.Garding.Pairing.FaithfulH1Embedding
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Embedding.SmoothCoreL2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral (TensorEigenIdx)

noncomputable section

open scoped Manifold ContDiff InnerProductSpace RealInnerProductSpace

namespace DifferentialGeometry.Analysis.Spectral

open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral (eigenvectorSmooth)
open DifferentialGeometry.Analysis.Elliptic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

/-- Test the weak rough Laplace equation against the smooth eigenmodes. -/
theorem tensorHs_coeff_eq_of_weak_laplacian
    (g : SmoothRiemannianMetric I M) {s : ℕ} {σ τ : ℝ} (hσ : 0 ≤ σ) (hτ : 0 ≤ τ)
    (u : TensorHs g 0 s σ) (f : TensorHs g 0 s τ)
    (hweak : ∀ T : SmoothCcTensor g 0 s,
      ⟪SmoothCcTensor.toL2 T, tensorHsToL2 (tensorResolventL2_isCompactOperator g 0 s) hτ f⟫_ℝ =
      ⟪SmoothCcTensor.toL2 (rawTensorConnLapSmooth g 0 s T),
        tensorHsToL2 (tensorResolventL2_isCompactOperator g 0 s) hσ u⟫_ℝ)
    (i : TensorEigenIdx g 0 s) :
    f.coeff i = -TensorEigenIdx.lambda i * u.coeff i := by
  have h := hweak (eigenvectorSmooth g 0 s i)
  rw [rawTensorConnLapSmooth_eigenvectorSmooth, map_smul, real_inner_smul_left,
    SmoothCcTensor.toL2_apply, eigenvectorSmooth_eq_basis, ← tensorL2Coeff_eq_inner,
    ← tensorL2Coeff_eq_inner, tensorHsToL2_tensorL2Coeff, tensorHsToL2_tensorL2Coeff] at h
  exact h

end DifferentialGeometry.Analysis.Spectral
