/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.EnergyBound.WeightedCoefficientL2Bound
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.Cross.RightDivergence
open DifferentialGeometry.Geometry.Curvature


noncomputable section

open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold Topology ContDiff BigOperators Matrix ENNReal NNReal
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace TensorSpectral


open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open DifferentialGeometry.Analysis.Laplacian.TensorRegularity
open DifferentialGeometry.Analysis.Laplacian.MetricExtension hiding chartTargetEuclid
open DifferentialGeometry.Analysis.Laplacian.ChartBilinearH1Compl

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

section MainBound

variable (g : SmoothRiemannianMetric I M) (r s : ℕ)

omit [CompleteSpace E] in
theorem crossRightGradCoeffDivLimit_hasChartELpBound
    (α : M) (P₀ : TensorCompIdx (E := E) r s)
    {A : TensorEigenIdx (I := I) g r s → ℝ≥0∞}
    (h0 : ∀ i, crossRightLimitELpNormSum g r s i α ≤ A i)
    (h1 : ∀ i, cutoffPartialLimitELpNormSum g r s i α ≤ A i) :
    ChartELpBound g α A (fun i => crossRightGradCoeffDivLimit g r s i α P₀) :=
  crossRightGradCoeffDivLimit_of_smoothLinearCombination g r s id α P₀
    (ChartELpBound.closed g α A)
    (ChartELpBound.crossRightLimitComponent_of_le h0)
    (ChartELpBound.cutoffPartialLpLimit_of_le h1)

omit [CompleteSpace E] in
theorem eLpNorm_crossRightGradCoeffDivLimit_le_uniform
    (α : M) (P₀ : TensorCompIdx (E := E) r s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i : TensorEigenIdx (I := I) g r s,
      eLpNorm (crossRightGradCoeffDivLimit g r s i α P₀) 2 (chartEnergyMeasure g α) ≤
        ENNReal.ofReal C * (crossRightLimitELpNormSum g r s i α + cutoffPartialLimitELpNormSum g r s i α) := by
  let A (i : TensorEigenIdx (I := I) g r s) := crossRightLimitELpNormSum g r s i α + cutoffPartialLimitELpNormSum g r s i α
  have h := crossRightGradCoeffDivLimit_hasChartELpBound g r s α P₀
    (A := A) (fun _ => le_self_add) (fun _ => le_add_self)
  exact h.uniform fun i => Filter.Eventually.of_forall fun _ hy =>
    crossRightGradCoeffDivLimit_eq_zero_off_chartCutoffSupport g r s i α P₀ hy

end MainBound

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry

end
