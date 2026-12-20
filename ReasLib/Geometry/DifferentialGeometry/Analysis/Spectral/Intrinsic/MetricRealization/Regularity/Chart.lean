/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.SupercriticalTensor
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.Component.ArbitraryOrderSobolevBound
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.Euclidean.WeakDerivative.Closedness
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.Euclidean.IteratedSobolevSpace.IteratedSobolevQuant
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Spectral
namespace MetricRealization

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Sobolev.Tensor
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Laplacian.TensorRegularity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩


/-- Absolute summability with k frequency factors suffices for chart
regularity of order k. Map the Hilbert expansion into L² and differentiate
the series there. -/
theorem tensorL2ChartComponent_memWkp_of_summable
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (u : TensorL2 r s g) (k : ℕ)
    (hs : Summable (fun i => |spectralCoeff g r s u i| * i.fst.frequency ^ k))
    (α : M) (P : TensorCompIdx (E := E) r s) :
    MemWkp k 2 (tensorL2ChartComponent g r s u α P) (chartTargetEuclid (I := I) α) := by
  let b := tensorResolventHilbertEigenbasisSigma
    (tensorResolventL2_isCompactOperator (I := I) g r s)
  let T := tensorL2ChartComponentCLM g r s α P
  have hsum := (b.hasSum_repr u).mapL T
  have h := eigenvectorChartComponent_hasWkpBound g r s k α P
  obtain ⟨C, hC, hbound⟩ := h.2.2.uniform
  have hΩ := chartTargetEuclid_isOpen (I := I) α
  have H (i : TensorSpectral.TensorEigenIdx (I := I) g r s) :
      MemWkp k 2 (T (b.repr u i • b i)) (chartTargetEuclid (I := I) α) ∧
      iteratedWeakSobolevNorm k 2 (T (b.repr u i • b i)) (chartTargetEuclid (I := I) α) ≤
        ENNReal.ofReal (C * (|spectralCoeff g r s u i| * i.fst.frequency ^ k)) := by
    unfold T b
    rw [map_smul, tensorL2ChartComponentCLM_apply, tensorResolventHilbertEigenbasisSigma_apply]
    obtain ⟨hm, he⟩ := (h.1 i).const_smul_of_ae_eq (by norm_num) hΩ
      (spectralCoeff g r s u i) (Lp.coeFn_smul (spectralCoeff g r s u i) (tensorL2ChartComponent g r s
        (tensorResolventEigenbasisVec (tensorResolventL2_isCompactOperator g r s) i) α P))
    refine ⟨hm, he.le.trans ((mul_le_mul_right (hbound i) _).trans ?_)⟩
    rw [eigenvectorSobolevEnergy, eigenvectorEnergy_eq_one, mul_one, Real.norm_eq_abs,
      ENNReal.ofReal_mul hC, ENNReal.ofReal_mul (abs_nonneg _), mul_left_comm]
  exact MemWkp.of_hasSum hΩ hsum (fun i => (H i).1) (hs.mul_left C) fun i => (H i).2

/-- A finite-order version of the chart estimate. The summable spectral
tail at p requires only order k+p of the field. -/
theorem tensorHs_chartComponent_memWkp
    (g : SmoothRiemannianMetric I M) (r s : ℕ) {p : ℝ}
    (hs : Summable (fun i : TensorSpectral.TensorEigenIdx (I := I) g r s =>
      tensorSobolevWeight i (-p))) (k : ℕ) (hσ : 0 ≤ (k : ℝ) + p)
    (v : TensorHs g r s ((k : ℝ) + p)) (α : M) (P : TensorCompIdx (E := E) r s) :
    MemWkp k 2 (tensorL2ChartComponent g r s
      (tensorHsToL2 (tensorResolventL2_isCompactOperator g r s) hσ v) α P)
      (chartTargetEuclid (I := I) α) :=
  tensorL2ChartComponent_memWkp_of_summable g r s _ k
    (spectralCoeff_frequency_summable g r s _ hs k hσ v rfl) α P

theorem spectralChartRegularity_of_eigenvalueTailSummable
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (h_tail : EigenvalueTailSummable (I := I) (M := M) g r s) :
    SpectralChartRegularity (I := I) (M := M) g r s := by
  intro u h_mem k α P₀
  obtain ⟨p, hp, hs⟩ := h_tail
  have hσ : 0 ≤ (k : ℝ) + p := by positivity
  obtain ⟨v, rfl⟩ := h_mem _ hσ
  exact tensorHs_chartComponent_memWkp g r s hs k hσ v α P₀

theorem spectralSmoothRealizesAsSmooth_of_eigenvalueTailSummable
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (h_tail : EigenvalueTailSummable (I := I) (M := M) g r s) :
    SpectralSmoothRealizesAsSmooth (I := I) (M := M) g r s :=
  spectralSmooth_realizesAsSmooth_of_reduction (I := I) (M := M) g r s
    (spectralChartRegularity_of_eigenvalueTailSummable (I := I) (M := M) g r s h_tail)
    (tensorSuperCriticalReconstruct (I := I) (M := M) g r s)

end MetricRealization
end Spectral
end Analysis
end DifferentialGeometry

end
