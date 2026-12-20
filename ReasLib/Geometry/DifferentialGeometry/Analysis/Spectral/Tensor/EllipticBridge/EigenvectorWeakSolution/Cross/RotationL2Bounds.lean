/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.EnergyBound.WeightedCoefficientL2Bound
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.Cutoff.ChartComponentL2Bound
open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Bundle Manifold Set MeasureTheory Filter Topology Function
open scoped Manifold Topology ContDiff Matrix InnerProductSpace BigOperators
  RealInnerProductSpace ENNReal NNReal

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

section CrossRotationENormBounds

variable (g : SmoothRiemannianMetric I M) (r s : ℕ)

omit [CompleteSpace E] in
theorem eLpNorm_crossLeftLimitComponent_le_uniform
    (α : M) (P : TensorCompIdx (E := E) r (s + 1)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ i : TensorEigenIdx (I := I) (M := M) g r s,
        eLpNorm ((crossLeftLimitComponent (I := I) (M := M)
            g r s i α P :
            Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) 2
            ((chartPulledWeightedMeasure (I := I) g α).restrict
              (chartTargetEuclid (I := I) (M := M) α))
          ≤ ENNReal.ofReal C *
            ENNReal.ofReal ‖tensorCovGradL2Compl (I := I) (M := M) g r s
              (eigenvectorResolvent (I := I) (M := M) g r s i)‖ := by
  obtain ⟨C, hC_nn, hC_bd⟩ := eLpNorm_tensorL2ChartComponentCutoff_le_uniform
    (I := I) (M := M) g r (s + 1) α P
  refine ⟨C, hC_nn, fun i => ?_⟩
  rw [crossLeftLimitComponent]
  exact hC_bd (tensorCovGradL2Compl (I := I) (M := M) g r s
    (eigenvectorResolvent (I := I) (M := M) g r s i))

omit [CompleteSpace E] in
theorem eLpNorm_crossRightLimitComponent_le_uniform
    (α : M) (P : TensorCompIdx (E := E) r s) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ i : TensorEigenIdx (I := I) (M := M) g r s,
        eLpNorm ((crossRightLimitComponent (I := I) (M := M)
            g r s i α P :
            Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) 2
            ((chartPulledWeightedMeasure (I := I) g α).restrict
              (chartTargetEuclid (I := I) (M := M) α))
          ≤ ENNReal.ofReal C *
            ENNReal.ofReal ‖TensorH1ComplToTensorL2 (I := I) (M := M) g r s
              (eigenvectorResolvent (I := I) (M := M) g r s i)‖ := by
  obtain ⟨C, hC_nn, hC_bd⟩ := eLpNorm_tensorL2ChartComponentCutoff_le_uniform
    (I := I) (M := M) g r s α P
  refine ⟨C, hC_nn, fun i => ?_⟩
  rw [crossRightLimitComponent]
  exact hC_bd (TensorH1ComplToTensorL2 (I := I) (M := M) g r s
    (eigenvectorResolvent (I := I) (M := M) g r s i))

omit [CompleteSpace E] in
theorem covPrincipalRotationCoeffLimit_hasChartELpBound
    (α : M) (P₀ : TensorCompIdx (E := E) r s)
    {A : TensorEigenIdx (I := I) g r s → ℝ≥0∞}
    (h0 : ∀ i, partialLimitELpNormSum g r s i α ≤ A i) :
    ChartELpBound g α A (fun i => covPrincipalRotationCoeffLimit g r s i α P₀) :=
  covPrincipalRotationCoeffLimit_of_smoothLinearCombination g r s id α P₀
    (ChartELpBound.closed g α A) (ChartELpBound.indicator g α A)
    (ChartELpBound.partialLpLimit_of_le h0)

omit [CompleteSpace E] in
theorem eLpNorm_covPrincipalRotationCoeffLimit_le_uniform
    (α : M) (P₀ : TensorCompIdx (E := E) r s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i : TensorEigenIdx (I := I) g r s,
      eLpNorm (covPrincipalRotationCoeffLimit g r s i α P₀) 2 (chartEnergyMeasure g α) ≤
        ENNReal.ofReal C * (partialLimitELpNormSum g r s i α) := by
  let A (i : TensorEigenIdx (I := I) g r s) := partialLimitELpNormSum g r s i α
  have h := covPrincipalRotationCoeffLimit_hasChartELpBound g r s α P₀
    (A := A) (fun _ => le_rfl)
  exact h.uniform fun i => Filter.Eventually.of_forall fun _ hy =>
    covPrincipalRotationCoeffLimit_eq_zero_off_chartCutoffSupport g r s i α P₀ hy

end CrossRotationENormBounds

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry

end
