/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Embedding.SmoothCore
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Jet.Bounds.IteratedCovariantDerivative
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.Regularity.SpectralSeriesSecondOrderSobolev
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Embedding.Inclusion
open DifferentialGeometry.Analysis.Sobolev.IntrinsicSobolev.SmoothCcTensorHs
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section

open Bundle MeasureTheory Set
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry.Analysis.Spectral

open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Sobolev.Tensor
open DifferentialGeometry.Integral.L2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

theorem ccToHsLin_repr
    (g : SmoothRiemannianMetric I M) (s : ℕ) {σ : ℝ} (hσ : 0 ≤ σ)
    (v : TensorHs (I := I) (M := M) g 0 s σ)
    (hv : (Function.support v.coeff).Finite) :
    ccToHsLin (I := I) (M := M) g s σ
        (tensorHsSmoothRepr (I := I) (M := M) v hv) = v := by
  apply TensorHs.ext
  funext i
  simp only [ccToHsLin_apply, ccTensorToHs_coeff]
  rw [SmoothCcTensor.toL2_apply,
    tensorHsSmoothRepr_toL2 (I := I) (M := M) hσ v hv,
    tensorHsToL2_tensorL2Coeff (I := I) (M := M) hσ]

theorem ccToHsLin_dense
    (g : SmoothRiemannianMetric I M) (s : ℕ) {σ : ℝ} (hσ : 0 ≤ σ) :
    DenseRange (ccToHsLin (I := I) (M := M) g s σ) := by
  classical
  refine (tensorHsFiniteSupportSubmodule_dense
    (I := I) (M := M) (g := g) (r := 0) (s := s) (σ := σ)).mono ?_
  intro v hv
  have hvfs : (Function.support v.coeff).Finite :=
    (TensorHs.mem_finiteSupportSubmodule (I := I) (M := M) v).mp hv
  exact ⟨tensorHsSmoothRepr (I := I) (M := M) v hvfs,
    ccToHsLin_repr (I := I) (M := M) g s hσ v hvfs⟩

end DifferentialGeometry.Analysis.Spectral

end
