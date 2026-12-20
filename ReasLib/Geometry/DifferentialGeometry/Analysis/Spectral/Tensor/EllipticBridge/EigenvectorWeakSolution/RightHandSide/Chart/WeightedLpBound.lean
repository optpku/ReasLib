/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.RightHandSide.Chart.Basic
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.Cross.RotationL2Bounds
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.LowerOrder.WeightedL2Bounds
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.Cross.RightDivergenceL2Bound
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal NNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace TensorSpectral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2

open DifferentialGeometry.Tensor.TensorRSRiemannian
open DifferentialGeometry.TensorRSNabla
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Laplacian.TensorRegularity
open DifferentialGeometry.Analysis.Laplacian.MetricExtension hiding chartTargetEuclid
open DifferentialGeometry.Analysis.Laplacian.ChartBilinearH1Compl

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

omit [CompleteSpace E] in
/-- Combine the raw chart limits before passing to the weighted norm. -/
theorem eigenvectorChartRHSNumerator_hasChartELpBound
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M) (P₀ : TensorCompIdx (E := E) r s)
    {A : TensorEigenIdx (I := I) g r s → ℝ≥0∞}
    (hu : ∀ i, eLpNorm (eigenvectorChartComponentFun g r s i α P₀) 2
      (chartEnergyMeasure g α) ≤ A i)
    (hl : ∀ i, crossLeftLimitELpNormSum g r s i α ≤ A i)
    (hr : ∀ i, crossRightLimitELpNormSum g r s i α ≤ A i)
    (hp : ∀ i, partialLimitELpNormSum g r s i α ≤ A i)
    (hc : ∀ i, componentLimitELpNormSum g r s i α ≤ A i)
    (hd : ∀ i, cutoffPartialLimitELpNormSum g r s i α ≤ A i) :
    ChartELpBound g α A (fun i => eigenvectorChartRHSNumerator g r s i α P₀) :=
  eigenvectorChartRHSNumerator_of_smoothLinearCombination g r s id α P₀
    (ChartELpBound.closed g α A) (ChartELpBound.of_le hu)
    (ChartELpBound.crossLeftLimitComponent_of_le hl)
    (ChartELpBound.crossRightLimitComponent_of_le hr)
    (covPrincipalRotationCoeffLimit_hasChartELpBound g r s α P₀ hp)
    (covLowerOrderRotationValueCoeffLimit_hasChartELpBound g r s α P₀ hp hc)
    (weightedGradCoeffDivLimit_hasChartELpBound g r s α P₀ hp hc)
    (crossRightGradCoeffDivLimit_hasChartELpBound g r s α P₀ hr hd)

omit [CompleteSpace E] in
theorem eigenvectorChartRHS_eLpNorm_le_uniform
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (α : M) (P₀ : TensorCompIdx (E := E) r s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i : TensorEigenIdx (I := I) g r s,
      eLpNorm (eigenvectorChartRHS g r s i α P₀) 2 (chartEnergyMeasure g α) ≤
        ENNReal.ofReal ((i.fst.val)⁻¹ * C) * eigenvectorChartRHSELpControl g r s i α P₀ := by
  have h : ChartELpBound g α (fun i => eigenvectorChartRHSELpControl g r s i α P₀)
      (fun i => eigenvectorChartRHSNumerator g r s i α P₀) := by
    apply eigenvectorChartRHSNumerator_hasChartELpBound
    all_goals
      intro i
      unfold eigenvectorChartRHSELpControl
    · iterate 4 refine le_trans ?_ le_self_add
      exact le_self_add
    · iterate 4 refine le_trans ?_ le_self_add
      exact le_add_self
    · iterate 3 refine le_trans ?_ le_self_add
      exact le_add_self
    · iterate 2 refine le_trans ?_ le_self_add
      exact le_add_self
    · iterate 1 refine le_trans ?_ le_self_add
      exact le_add_self
    · exact le_add_self
  obtain ⟨C, hC, h⟩ := h.uniform fun i =>
    eigenvectorChartRHSNumerator_ae_zero_off_chartCutoffSupport_weighted g r s i α P₀
  refine ⟨C, hC, fun i => ?_⟩
  have hμ := inv_nonneg.mpr i.fst.val_pos.le
  rw [eigenvectorChartRHS_eq_eigenvalue_inv_smul_numerator, eLpNorm_const_smul,
    Real.enorm_of_nonneg hμ, ENNReal.ofReal_mul hμ, mul_assoc]
  exact mul_le_mul_right (h i) _

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry

end
