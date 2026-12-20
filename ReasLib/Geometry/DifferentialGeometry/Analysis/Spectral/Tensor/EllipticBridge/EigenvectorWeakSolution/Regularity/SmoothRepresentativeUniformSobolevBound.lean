/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.Component.ArbitraryOrderSobolevBound
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.Regularity.SmoothRepresentativeSecondOrderSobolev
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.Tensor.Chart.Locality
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Curvature

noncomputable section


open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal NNReal BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace TensorSpectral

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open DifferentialGeometry.Analysis.Sobolev.Tensor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩


omit [CompleteSpace E] in
/-- A normalized eigenfield has order-2k manifold norm bounded by a
constant times the k-th power of its shifted Laplace eigenvalue. -/
theorem eigenvectorSmooth_wtwokTwoNorm_le_uniform
    (g : SmoothRiemannianMetric I M) (r s k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i : TensorEigenIdx (I := I) g r s,
      wtwokTwoNorm g k (eigenvectorSmooth g r s i) ≤
        ENNReal.ofReal (C * i.fst.val⁻¹ ^ k) := by
  classical
  have h : ENNReal.HasPolynomialBound (fun _ => 1) (eigenvectorSobolevEnergy g r s (2 * k))
      (fun i => wtwokTwoNorm g k (eigenvectorSmooth g r s i)) := by
    simp only [wtwokTwoNorm_eq_finset_sum]
    refine ENNReal.HasPolynomialBound.sum _ (fun α _ => ?_) (fun _ => le_rfl)
    refine ENNReal.HasPolynomialBound.sum _ (fun a _ => ?_) (fun _ => le_rfl)
    refine ENNReal.HasPolynomialBound.sum _ (fun b _ => ?_) (fun _ => le_rfl)
    refine (eigenvectorChartComponent_hasWkpBound g r s (2 * k) α (a, b)).2.2.mono fun i => ?_
    exact (wkpNorm_congr_ae (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      (chartTargetEuclid_isOpen (I := I) α)
      (eigenvectorSmooth_tensorChartComp_aeEq_chartComponentFun g r s i α a b)).le
  obtain ⟨C, hC, hc⟩ := h.uniform
  refine ⟨C, hC, fun i => (hc i).trans ?_⟩
  rw [eigenvectorSobolevEnergy, eigenvectorEnergy_eq_one, mul_one,
    i.fst.frequency_even_pow, ENNReal.ofReal_mul hC]

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry

end
