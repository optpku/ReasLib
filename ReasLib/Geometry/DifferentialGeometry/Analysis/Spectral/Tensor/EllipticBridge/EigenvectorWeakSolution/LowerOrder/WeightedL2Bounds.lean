/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.EnergyBound.WeightedCoefficientL2Bound
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.LowerOrder.ChartSobolevBounds.VanishingOffKernel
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
open DifferentialGeometry.Analysis.Laplacian.MetricExtension hiding chartTargetEuclid
open DifferentialGeometry.Analysis.Laplacian.ChartBilinearH1Compl
open DifferentialGeometry.Analysis.Laplacian.TensorRegularity

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

section LowerOrderENormBounds

variable (g : SmoothRiemannianMetric I M) (r s : ℕ)

omit [CompleteSpace E] in
lemma partialLpLimit_ae_zero_off_chartCutoffSupport_weighted
    (i : TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P : TensorCompIdx (E := E) r s)
    (k : Fin (Module.finrank ℝ E)) :
    ∀ᵐ y ∂((chartPulledWeightedMeasure (I := I) g α).restrict
        (chartTargetEuclid (I := I) (M := M) α)),
      y ∉ chartCutoffSupport (I := I) (M := M) α →
        ((partialLpLimit (I := I) (M := M) g r s i α P k :
          Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) y = 0 := by
  exact (chartPulledWeightedMeasure_restrict_absolutelyContinuous g α).ae_le
    (partialLpLimit_ae_zero_off g r s i α P k)

omit [CompleteSpace E] in
lemma partialLpLimit_memLp_weighted
    (i : TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P : TensorCompIdx (E := E) r s)
    (k : Fin (Module.finrank ℝ E)) :
    MemLp (fun y => ((partialLpLimit (I := I) (M := M)
        g r s i α P k :
        Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) y) 2
      ((chartPulledWeightedMeasure (I := I) g α).restrict
        (chartTargetEuclid (I := I) (M := M) α)) := by
  exact memLp_chartPulledWeightedMeasure_of_memLp_volume_of_ae_zero_off_compact g α
    (chartCutoffSupport_isCompact (I := I) α) (chartCutoffSupport_measurableSet (I := I) α)
    (chartCutoffSupport_subset_target (I := I) α)
    (partialLpLimit_ae_zero_off g r s i α P k) (Lp.memLp _)

omit [CompleteSpace E] in
theorem covLowerOrderRotationValueCoeffLimit_hasChartELpBound
    (α : M) (P₀ : TensorCompIdx (E := E) r s)
    {A : TensorEigenIdx (I := I) g r s → ℝ≥0∞}
    (h0 : ∀ i, partialLimitELpNormSum g r s i α ≤ A i)
    (h1 : ∀ i, componentLimitELpNormSum g r s i α ≤ A i) :
    ChartELpBound g α A (fun i => covLowerOrderRotationValueCoeffLimit g r s i α P₀) :=
  covLowerOrderRotationValueCoeffLimit_of_smoothLinearCombination g r s id α P₀
    (ChartELpBound.closed g α A) (ChartELpBound.indicator g α A)
    (ChartELpBound.partialLpLimit_of_le h0)
    (ChartELpBound.componentLpLimit_of_le h1)

omit [CompleteSpace E] in
theorem eLpNorm_covLowerOrderRotationValueCoeffLimit_le_uniform
    (α : M) (P₀ : TensorCompIdx (E := E) r s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i : TensorEigenIdx (I := I) g r s,
      eLpNorm (covLowerOrderRotationValueCoeffLimit g r s i α P₀) 2 (chartEnergyMeasure g α) ≤
        ENNReal.ofReal C * (partialLimitELpNormSum g r s i α + componentLimitELpNormSum g r s i α) := by
  let A (i : TensorEigenIdx (I := I) g r s) := partialLimitELpNormSum g r s i α + componentLimitELpNormSum g r s i α
  have h := covLowerOrderRotationValueCoeffLimit_hasChartELpBound g r s α P₀
    (A := A) (fun _ => le_self_add) (fun _ => le_add_self)
  exact h.uniform fun i => Filter.Eventually.of_forall fun _ hy =>
    covLowerOrderRotationValueCoeffLimit_eq_zero_off_chartCutoffSupport g r s i α P₀ hy

omit [CompleteSpace E] in
theorem weightedGradCoeffDivLimit_hasChartELpBound
    (α : M) (P₀ : TensorCompIdx (E := E) r s)
    {A : TensorEigenIdx (I := I) g r s → ℝ≥0∞}
    (h0 : ∀ i, partialLimitELpNormSum g r s i α ≤ A i)
    (h1 : ∀ i, componentLimitELpNormSum g r s i α ≤ A i)
    (l : Fin (Module.finrank ℝ E)) :
    ChartELpBound g α A (fun i => weightedGradCoeffDivLimit g r s i α P₀ l) :=
  weightedGradCoeffDivLimit_of_smoothLinearCombination g r s id α P₀
    (ChartELpBound.closed g α A) (ChartELpBound.indicator g α A)
    (ChartELpBound.partialLpLimit_of_le h0)
    (ChartELpBound.componentLpLimit_of_le h1) l

omit [CompleteSpace E] in
theorem eLpNorm_weightedGradCoeffDivLimit_le_uniform
    (α : M) (P₀ : TensorCompIdx (E := E) r s)
    (l : Fin (Module.finrank ℝ E)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i : TensorEigenIdx (I := I) g r s,
      eLpNorm (weightedGradCoeffDivLimit g r s i α P₀ l) 2 (chartEnergyMeasure g α) ≤
        ENNReal.ofReal C * (componentLimitELpNormSum g r s i α + partialLimitELpNormSum g r s i α) := by
  let A (i : TensorEigenIdx (I := I) g r s) := componentLimitELpNormSum g r s i α + partialLimitELpNormSum g r s i α
  have h := weightedGradCoeffDivLimit_hasChartELpBound g r s α P₀
    (A := A) (fun _ => le_add_self) (fun _ => le_self_add) l
  exact h.uniform fun i => Filter.Eventually.of_forall fun _ hy =>
    weightedGradCoeffDivLimit_eq_zero_off_chartCutoffSupport g r s i α P₀ l hy

end LowerOrderENormBounds

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry

end
