/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.RightHandSide.Chart.WeightedLpBound
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.EnergyBound.PartialLpLimitBounds
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.RightHandSide.Chart.Regularity


open DifferentialGeometry.Analysis.Spectral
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

open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open DifferentialGeometry.Analysis.Laplacian.TensorRegularity
open DifferentialGeometry.Analysis.Laplacian.MetricExtension hiding chartTargetEuclid
open DifferentialGeometry.Analysis.Laplacian.ChartBilinearH1Compl

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

section Energy

variable (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)

omit [CompleteSpace E]

/-- Reference energy of a resolvent mode in the tensor L² space. -/
def eigenvectorEnergy (i : TensorEigenIdx (I := I) g r s) : ℝ≥0∞ :=
  ENNReal.ofReal ‖tensorResolventEigenbasisVec (tensorResolventL2_isCompactOperator g r s) i‖

lemma eigenvectorEnergy_eq_one (i : TensorEigenIdx (I := I) g r s) :
    eigenvectorEnergy g r s i = 1 := by
  unfold eigenvectorEnergy
  rw [(tensorResolventEigenbasisVec_orthonormal
    (tensorResolventL2_isCompactOperator g r s)).norm_eq_one i, ENNReal.ofReal_one]

private abbrev EnergyBound :=
  ENNReal.HasPolynomialBound (fun _ => 1) (eigenvectorEnergy g r s)

private lemma eigenvectorResolvent_norm_le_eigenvector (i : TensorEigenIdx (I := I) g r s) :
    ‖eigenvectorResolvent g r s i‖ ≤
      ‖tensorResolventEigenbasisVec (tensorResolventL2_isCompactOperator g r s) i‖ := by
  rw [eigenvectorResolvent_h1Norm_eq]
  exact mul_le_of_le_one_left (norm_nonneg _) (Real.sqrt_le_one.mpr i.fst.mem_unit_interval.2)

private lemma eigenvectorResolvent_l2_le_energy (i : TensorEigenIdx (I := I) g r s) :
    ENNReal.ofReal ‖TensorH1ComplToTensorL2 g r s (eigenvectorResolvent g r s i)‖ ≤
      eigenvectorEnergy g r s i :=
  ENNReal.ofReal_le_ofReal ((norm_TensorH1ComplToTensorL2_apply_le g r s _).trans
    (eigenvectorResolvent_norm_le_eigenvector g r s i))

/-- Transfer the energy estimate for a family of partial derivatives from
Lebesgue measure to the chart measure using its common compact support. -/
private lemma partial_energyBound
    {K : Set EuclN} (hK : IsCompact K) (hs : K ⊆ chartTargetEuclid (I := I) α)
    (f : TensorEigenIdx (I := I) g r s → EuclN → ℝ)
    (hz : ∀ i, ∀ᵐ y ∂chartLebesgueMeasure (I := I) α, y ∉ K → f i y = 0)
    (h : ∃ C : ℝ, 0 ≤ C ∧ ∀ i,
      eLpNorm (f i) 2 (chartLebesgueMeasure (I := I) α) ≤
        ENNReal.ofReal (C * Real.sqrt i.fst.val) * eigenvectorEnergy g r s i) :
    EnergyBound g r s (fun i => eLpNorm (f i) 2 (chartEnergyMeasure g α)) := by
  obtain ⟨B, hB, hμ⟩ :=
    eLpNorm_euclideanChartMeasure_le_of_ae_zero_off (F := ℝ) g α hK hs 2
  obtain ⟨C, hC, h⟩ := h
  refine ENNReal.HasPolynomialBound.of_uniform (mul_nonneg hB.le hC) fun i =>
    (hμ _ (hz i)).trans ?_
  rw [ENNReal.ofReal_mul hB.le, mul_assoc]
  apply mul_le_mul_right
  exact (h i).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal
    (mul_le_of_le_one_right hC (Real.sqrt_le_one.mpr i.fst.mem_unit_interval.2))) _)

theorem eigenvectorChartRHSELpControl_le_energy (P₀ : TensorCompIdx (E := E) r s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i : TensorEigenIdx (I := I) g r s,
      eigenvectorChartRHSELpControl g r s i α P₀ ≤
        ENNReal.ofReal C *
          ENNReal.ofReal ‖tensorResolventEigenbasisVec (tensorResolventL2_isCompactOperator g r s) i‖ := by
  suffices EnergyBound g r s (fun i => eigenvectorChartRHSELpControl g r s i α P₀) from
    ENNReal.HasPolynomialBound.uniform this
  have hw : ∀ _ : TensorEigenIdx (I := I) g r s, (1 : ℝ) ≤ 1 := fun _ => le_rfl
  unfold eigenvectorChartRHSELpControl
  refine (((((ENNReal.HasPolynomialBound.add ?_ ?_ hw).add ?_ hw).add ?_ hw).add ?_ hw).add ?_ hw)
  · obtain ⟨C, hC, h⟩ := eLpNorm_tensorL2ChartComponent_le_uniform g r s α P₀
    exact ENNReal.HasPolynomialBound.of_uniform hC fun i =>
      h (tensorResolventEigenbasisVec (tensorResolventL2_isCompactOperator g r s) i)
  · unfold crossLeftLimitELpNormSum
    refine ENNReal.HasPolynomialBound.sum _ (fun P _ => ?_) hw
    obtain ⟨C, hC, h⟩ := eLpNorm_crossLeftLimitComponent_le_uniform g r s α P
    refine ENNReal.HasPolynomialBound.of_uniform hC fun i => (h i).trans ?_
    exact mul_le_mul_right (ENNReal.ofReal_le_ofReal
      ((tensorCovGradL2Compl_apply_norm_le g r s _).trans
        (eigenvectorResolvent_norm_le_eigenvector g r s i))) _
  · unfold crossRightLimitELpNormSum
    refine ENNReal.HasPolynomialBound.sum _ (fun P _ => ?_) hw
    obtain ⟨C, hC, h⟩ := eLpNorm_crossRightLimitComponent_le_uniform g r s α P
    exact ENNReal.HasPolynomialBound.of_uniform hC fun i =>
      (h i).trans (mul_le_mul_right (eigenvectorResolvent_l2_le_energy g r s i) _)
  · unfold partialLimitELpNormSum
    refine ENNReal.HasPolynomialBound.sum _ (fun P _ =>
      ENNReal.HasPolynomialBound.sum _ (fun k _ => ?_) hw) hw
    exact partial_energyBound g r s α (chartCutoffSupport_isCompact (I := I) α)
      (chartCutoffSupport_subset_target (I := I) α)
      (fun i => partialLpLimit g r s i α P k) (fun i => partialLpLimit_ae_zero_off g r s i α P k)
      (partialLpLimit_eLpNorm_le g r s α P k)
  · unfold componentLimitELpNormSum
    refine ENNReal.HasPolynomialBound.sum _ (fun P _ => ?_) hw
    obtain ⟨C, hC, h⟩ := eLpNorm_tensorL2ChartComponent_le_uniform g r s α P
    refine ENNReal.HasPolynomialBound.of_uniform hC fun i => ?_
    rw [componentLpLimit_eq_tensorL2ChartComponent]
    exact (h _).trans (mul_le_mul_right (eigenvectorResolvent_l2_le_energy g r s i) _)
  · unfold cutoffPartialLimitELpNormSum
    refine ENNReal.HasPolynomialBound.sum _ (fun P _ =>
      ENNReal.HasPolynomialBound.sum _ (fun k _ => ?_) hw) hw
    exact partial_energyBound g r s α (cutoffChartKernelEuclid_isCompact (I := I) α)
      (cutoffChartKernelEuclid_subset_chartTargetEuclid (I := I) α)
      (fun i => cutoffPartialLpLimit g r s i α P k)
      (fun i => cutoffPartialLpLimit_ae_zero_off_cutoffChartKernelEuclid g r s i α P k)
      (cutoffPartialLpLimit_eLpNorm_le g r s α P k)

end Energy

open DifferentialGeometry.Analysis.Spectral in
omit [CompleteSpace E] in
theorem eigenvectorChartRHS_eLpNorm_le_energy
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (α : M) (P₀ : TensorCompIdx (E := E) r s) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ i : TensorEigenIdx (I := I) (M := M) g r s,
        eLpNorm (eigenvectorChartRHS (I := I) (M := M)
            g r s i α P₀) 2
            ((chartPulledWeightedMeasure (I := I) g α).restrict
              (chartTargetEuclid (I := I) (M := M) α))
          ≤ ENNReal.ofReal (C * (i.fst.val)⁻¹) *
            ENNReal.ofReal
              ‖tensorResolventEigenbasisVec (I := I) (M := M)
                (tensorResolventL2_isCompactOperator (I := I) (M := M)
                  g r s) i‖ := by
  obtain ⟨C, hC, h⟩ := eigenvectorChartRHS_eLpNorm_le_uniform g r s α P₀
  obtain ⟨D, hD, hd⟩ := eigenvectorChartRHSELpControl_le_energy g r s α P₀
  refine ⟨C * D, mul_nonneg hC hD, fun i =>
    (h i).trans ((mul_le_mul_right (hd i) _).trans_eq ?_)⟩
  rw [← mul_assoc, ← ENNReal.ofReal_mul (mul_nonneg (inv_pos.mpr i.fst.val_pos).le hC),
    mul_assoc, mul_comm (i.fst.val)⁻¹]

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry

end
