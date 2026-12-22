/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Parabolic.MaximalRegularity.Spectral.Synthesis
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.Embedding.Reverse.HebeyToHilbertSobolev
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Embedding.SmoothCompactSupportDense
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Jet.Bounds.IteratedCovariantDerivative
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.Garding.Spectrum.EigenCombination
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.TensorHilbert.Hilbert.Defs
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral (TensorEigenIdx)
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Analysis.Sobolev.IntrinsicSobolev
open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Spectral

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2

open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Sobolev.Tensor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

open DifferentialGeometry.Analysis.Parabolic.TensorSpectral (eigenvectorSmooth) in
theorem ccEigen_norm_sq
    (g : SmoothRiemannianMetric I M) (s : ℕ) (σ : ℝ)
    (i : TensorEigenIdx (I := I) (M := M) g 0 s) :
    ‖ccTensorToHs (I := I) (M := M) g s σ
        (eigenvectorSmooth (I := I) (M := M) g 0 s i)‖ ^ 2 =
      tensorSobolevWeight (I := I) (M := M) i σ := by
  rw [ccToHs_eigen, Parabolic.MaximalRegularity.norm_tensorHsBasisVec,
    Real.sq_sqrt (tensorSobolevWeight_nonneg i σ)]

open DifferentialGeometry.Analysis.Parabolic.TensorSpectral (eigenvectorSmooth) in
private theorem eigen_cc_norm
    (g : SmoothRiemannianMetric I M) (s k : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g 0 s) :
    ‖ccTensorToHs (I := I) (M := M) g s
        ((2 * (2 * k) : ℕ) : ℝ)
        (eigenvectorSmooth (I := I) (M := M) g 0 s i)‖ =
      (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ (2 * k) := by
  have hsq := ccEigen_norm_sq (I := I) (M := M) g s
    ((2 * (2 * k) : ℕ) : ℝ) i
  unfold tensorSobolevWeight at hsq
  conv_rhs at hsq => rw [Real.rpow_natCast, Nat.mul_comm 2, pow_mul]
  exact (sq_eq_sq₀ (norm_nonneg _) (pow_nonneg
    (add_nonneg zero_le_one (tensor_lambda_nonneg i)) _)).mp hsq

open DifferentialGeometry.Analysis.Parabolic.TensorSpectral (eigenvectorSmooth) in
theorem eigen_toHs_le
    (g : SmoothRiemannianMetric I M) (s k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ i : TensorEigenIdx (I := I) (M := M) g 0 s,
        ‖SmoothCcTensor.toHs (g := g) (r := 0) (s := s) (2 * k)
            (eigenvectorSmooth (I := I) (M := M) g 0 s i)‖ ≤
          C * (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ (2 * k) := by
  classical
  obtain ⟨Crev, hCrev_nn, hrev⟩ :=
    exists_toHs_norm_le_iteratedCovGrad_tensorL2Norm_sum
      (I := I) (M := M) g 0 s (2 * k)
  obtain ⟨Cjet, hCjet_nn, hjet⟩ :=
    hsJet_le (I := I) (M := M) g s (2 * (2 * k))
  refine ⟨Crev * Cjet, mul_nonneg hCrev_nn hCjet_nn, fun i => ?_⟩
  set ei := eigenvectorSmooth (I := I) (M := M) g 0 s i with hei_def
  have hrev_i := hrev ei
  have hjet_i := hjet ei
  have hsum_eq :
      (∑ j ∈ Finset.range (2 * (2 * k) + 1),
          tensorL2Norm (I := I) (M := M) g 0 (s + j)
            (iteratedCovGrad g 0 s j ei).toFun) =
        ∑ j ∈ Finset.range (2 * (2 * k) + 1),
          ‖iteratedCovGrad g 0 s j ei‖ := by
    refine Finset.sum_congr rfl (fun j _ => ?_)
    exact (SmoothCcTensor.norm_def (iteratedCovGrad g 0 s j ei)).symm
  rw [eigen_cc_norm (I := I) (M := M) g s k i] at hjet_i
  calc
    ‖SmoothCcTensor.toHs (g := g) (r := 0) (s := s) (2 * k) ei‖
        ≤ Crev * ∑ j ∈ Finset.range (2 * (2 * k) + 1),
            tensorL2Norm (I := I) (M := M) g 0 (s + j)
              (iteratedCovGrad g 0 s j ei).toFun := hrev_i
    _ = Crev * ∑ j ∈ Finset.range (2 * (2 * k) + 1),
          ‖iteratedCovGrad g 0 s j ei‖ := by rw [hsum_eq]
    _ ≤ Crev *
          (Cjet * (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ (2 * k)) :=
      mul_le_mul_of_nonneg_left hjet_i hCrev_nn
    _ = (Crev * Cjet) *
          (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ (2 * k) := by ring

end Spectral
end Analysis
end DifferentialGeometry
