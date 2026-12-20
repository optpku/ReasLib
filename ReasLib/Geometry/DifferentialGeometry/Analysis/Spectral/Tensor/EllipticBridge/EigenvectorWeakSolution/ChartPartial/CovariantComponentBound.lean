/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.CovariantDerivative.ChartIdentity
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.L2
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.Representation.TensorReprFromFrame
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.CovariantDerivative.PartitionOfUnityLeibniz
import ReasLib.Geometry.DifferentialGeometry.Analysis.Elliptic.TensorRegularity.CovDeriv.ChartForm
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.Estimates.ChristoffelCorrection.CovL2BoundFromH1
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.Estimates.ChartComponent.ComponentL2BoundUniform
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.ChartTensor.ChartGeometry.GoodSetMeasure
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.Manifold.Measure.UniformChartComparison
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection


noncomputable section


open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal NNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace TensorSpectral

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2

open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Laplacian.TensorRegularity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
/-- Any scalar localization that bounds tensor components in L² also controls
the localized chart covariant derivative by the H¹ norm. -/
theorem eLpNorm_localized_covDeriv_le
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (S : SmoothCcTensorH1 g r s)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E)) (m : Fin (Module.finrank ℝ E))
    (χ : M → ℝ) {F : EuclN → ℝ} {C : ℝ}
    (hf : ∀ y ∈ chartTargetEuclid (I := I) α, F y = chartPushedRaw I α χ y *
      chartPushedRaw I α (tensorChartComponentRaw g r (s + 1) (covGrad g r s S.toCcTensor)
        α Idx (Fin.cons m Jdx)) y)
    (hb : eLpNorm F 2 (chartLebesgueMeasure (I := I) α) ≤
      ENNReal.ofReal C * ENNReal.ofReal ‖covGrad g r s S.toCcTensor‖) :
        eLpNorm
          (fun y : EuclN =>
            chartPushedRaw (I := I) (M := M) α χ y *
              tensorChartComponentProjection (E := E) r s Idx Jdx
                ((trivializationAt (TensorRSModel r s ℝ E)
                    (fun z : M => TensorRSSpace r s I z) α).continuousLinearMapAt ℝ
                  ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))
                  (chartTensorRSCovariantDerivative (I := I) r s g α
                    S.toCcTensor.toSection
                    (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α m)
                    ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)))))
          2 ((volume : Measure EuclN).restrict
              (chartTargetEuclid (I := I) (M := M) α))
        ≤ ENNReal.ofReal C * (‖S‖₊ : ℝ≥0∞) := by
  have he : ∀ᵐ y ∂(volume : Measure EuclN).restrict (chartTargetEuclid (I := I) α),
      chartPushedRaw I α χ y *
              tensorChartComponentProjection (E := E) r s Idx Jdx
                ((trivializationAt (TensorRSModel r s ℝ E)
                    (fun z : M => TensorRSSpace r s I z) α).continuousLinearMapAt ℝ
                  ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))
                  (chartTensorRSCovariantDerivative (I := I) r s g α
                    S.toCcTensor.toSection
                    (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α m)
                    ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)))) = F y := by
    filter_upwards [ae_restrict_mem (chartTargetEuclid_isOpen (I := I) α).measurableSet] with y hy
    rw [hf y hy, tensorChartComponentProjection_covDeriv_eq_covGrad g r s S.toCcTensor
      α m Idx Jdx hy, chartPushedRaw_apply_of_mem (I := I) α
        (tensorChartComponentRaw g r (s + 1) (covGrad g r s S.toCcTensor) α Idx (Fin.cons m Jdx)) hy]
  rw [eLpNorm_congr_ae he]
  refine hb.trans (mul_le_mul' le_rfl ?_)
  simpa only [ofReal_norm, enorm_eq_nnnorm] using
    ENNReal.ofReal_le_ofReal (norm_covGrad_toCcTensor_le g r s S)

omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] in
theorem exists_const_sum_eLpNorm_pou_covDerivComponent_le_uniform
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : SmoothCcTensorH1 g r s)
      (Idx : Fin r → Fin (Module.finrank ℝ E))
      (Jdx : Fin s → Fin (Module.finrank ℝ E)),
      ∑ m : Fin (Module.finrank ℝ E),
        eLpNorm
          (fun y : EuclN =>
            chartPushedRaw (I := I) (M := M) α (⇑(chartAtlasPOU I M α)) y *
              tensorChartComponentProjection (E := E) r s Idx Jdx
                ((trivializationAt (TensorRSModel r s ℝ E)
                    (fun z : M => TensorRSSpace r s I z) α).continuousLinearMapAt ℝ
                  ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))
                  (chartTensorRSCovariantDerivative (I := I) r s g α
                    S.toCcTensor.toSection
                    (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α m)
                    ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)))))
          2 ((volume : Measure EuclN).restrict
              (chartTargetEuclid (I := I) (M := M) α))
        ≤ ENNReal.ofReal C * (‖S‖₊ : ℝ≥0∞) := by
  classical
  obtain ⟨C₀, hC₀_nn, h⟩ := tensorChartComponent_eLpNorm_le_uniform g r (s + 1) α
  refine ⟨(Module.finrank ℝ E : ℝ) * C₀,
    mul_nonneg (Nat.cast_nonneg _) hC₀_nn, ?_⟩
  intro S Idx Jdx
  refine (Finset.sum_le_sum fun m _ => eLpNorm_localized_covDeriv_le g r s α S Idx Jdx m
    (chartAtlasPOU I M α) (fun _ hy =>
      tensorChartComponent_eq_chartPushedRaw_pou_mul_chartPushedRaw_raw_on_target
        g r (s + 1) (covGrad g r s S.toCcTensor) α Idx (Fin.cons m Jdx) hy)
    (h (covGrad g r s S.toCcTensor) Idx (Fin.cons m Jdx))).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [show ENNReal.ofReal ((Module.finrank ℝ E : ℝ) * C₀) =
        (Module.finrank ℝ E : ℝ≥0∞) * ENNReal.ofReal C₀ by
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]]
  rw [mul_assoc]

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry

end
