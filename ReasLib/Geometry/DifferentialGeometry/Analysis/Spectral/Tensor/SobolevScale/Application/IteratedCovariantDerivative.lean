/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Jet.Bounds.IteratedCovariantDerivative
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Embedding.SmoothCompactSupportDense
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Iterated.Linear

/-! # Covariant differentiation on the Sobolev scale

Restriction from any admissible source order is built into the operator.
The sharp smooth-core estimate therefore suffices at every higher order.
-/

noncomputable section

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Spectral

open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Sobolev
    DifferentialGeometry.Analysis.Spectral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

private noncomputable def iterCovGradCcLin
    (g : SmoothRiemannianMetric I M) (s j : ℕ) :
    SmoothCcTensor g 0 s →ₗ[ℝ] SmoothCcTensor g 0 (s + j) where
  toFun := iteratedCovGrad g 0 s j
  map_add' := iteratedCovGrad_add g 0 s j
  map_smul' := iteratedCovGrad_smul g 0 s j

/-- The `j`-fold derivative of a rank-`s` covariant tensor, with values
in Hᵏ and input regularity at least `k + j`. -/
def iterCovGradHs (g : SmoothRiemannianMetric I M) (s j k : ℕ) {σ : ℝ}
    (h : ((k + j : ℕ) : ℝ) ≤ σ) :
    TensorHs g 0 s σ →L[ℝ] TensorHs g 0 (s + j) (k : ℝ) :=
  (((ccToHsLin g (s + j) (k : ℝ)).comp
    (iterCovGradCcLin g s j)).extendOfNorm
      (ccToHsLin g s ((k + j : ℕ) : ℝ))).comp (tensorHsInclusion h)

theorem iterCovGradHs_apply_ccTensorToHs
    (g : SmoothRiemannianMetric I M) (s j k : ℕ) {σ : ℝ}
    (h : ((k + j : ℕ) : ℝ) ≤ σ) (W : SmoothCcTensor g 0 s) :
    iterCovGradHs g s j k h (ccTensorToHs g s σ W) =
      ccTensorToHs g (s + j) (k : ℝ) (iteratedCovGrad g 0 s j W) := by
  rw [iterCovGradHs, ContinuousLinearMap.comp_apply, tensorHsInclusion_ccTensorToHs]
  let A := (ccToHsLin g (s + j) (k : ℝ)).comp (iterCovGradCcLin g s j)
  let B := ccToHsLin g s ((k + j : ℕ) : ℝ)
  change A.extendOfNorm B (B W) = A W
  apply LinearMap.extendOfNorm_eq (ccToHsLin_dense g s (by positivity))
  obtain ⟨C, _, hC⟩ := ccGrad_le g s j k
  exact ⟨C, hC⟩

end Spectral
end Analysis
end DifferentialGeometry

end
