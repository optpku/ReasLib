/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.SmoothRepresentative
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Regularity.Chart
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Counting.Weyl
open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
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
open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Explicit Gårding estimate at spectral order 2k+p for a summable tail
at p. The loss p comes solely from Cauchy–Schwarz on the coefficients. -/
theorem tensorHsSmoothRepr_le_of_tail
    (g : SmoothRiemannianMetric I M) (r s : ℕ) {p : ℝ}
    (hs : Summable (fun i : TensorSpectral.TensorEigenIdx (I := I) g r s =>
      tensorSobolevWeight i (-p))) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (T : TensorHs g r s (2 * (k : ℝ) + p))
      (ht : (Function.support T.coeff).Finite),
      wtwokTwoNorm g k (tensorHsSmoothRepr T ht) ≤ ENNReal.ofReal (C * ‖T‖) := by
  obtain ⟨C, hC, h⟩ := tensorHsSmoothRepr_wtwokTwoNorm_le_uniform g r s k
  refine ⟨C * Real.sqrt (∑' i : TensorSpectral.TensorEigenIdx (I := I) g r s,
    tensorSobolevWeight i (-p)), mul_nonneg hC (Real.sqrt_nonneg _), fun T ht => ?_⟩
  obtain ⟨hsum, hle⟩ := T.weighted_abs_summable_and_le hs (t := (k : ℝ)) rfl
  refine (h T ht).trans ?_
  rw [mul_assoc, ENNReal.ofReal_mul hC]
  refine mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _
  simp_rw [← tensorSobolevWeight_natCast]
  exact (hsum.sum_le_tsum ht.toFinset
    (fun i _ => mul_nonneg (abs_nonneg _) (tensorSobolevWeight_nonneg i _))).trans hle

theorem iteratedGardingExtensionBound_of_eigenvalueTailSummable
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (h_tail : EigenvalueTailSummable (I := I) (M := M) g r s) :
    IteratedGardingExtensionBound (I := I) (M := M) g r s := by
  classical
  obtain ⟨p, hp, hs⟩ := h_tail
  intro k
  obtain ⟨C, hC, h⟩ := tensorHsSmoothRepr_le_of_tail g r s hs k
  refine ⟨2 * (k : ℝ) + p, by positivity, C, hC, fun T ht => ?_⟩
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (h T ht)).trans_eq
    (ENNReal.toReal_ofReal (mul_nonneg hC (norm_nonneg _)))

theorem iteratedGardingExtensionBound_of_countingBound
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (h : EigenvalueCountingBound (I := I) (M := M) g r s) :
    IteratedGardingExtensionBound (I := I) (M := M) g r s :=
  iteratedGardingExtensionBound_of_eigenvalueTailSummable (I := I) (M := M) g r s
    (eigenvalueTailSummable_of_countingBound (I := I) (M := M) g r s h)

end MetricRealization
end Spectral
end Analysis
end DifferentialGeometry

end
