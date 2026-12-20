/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.RightHandSide.Chart.Sobolev.Control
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

open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open DifferentialGeometry.Analysis.Laplacian.TensorRegularity

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

omit [CompleteSpace E] in
theorem weightedGradCoeffDivLimit_memWkp
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P₀ : TensorCompIdx (E := E) r s)
    (l : Fin (Module.finrank ℝ E)) (K : ℕ)
    (h_pou : eigenvectorResolventChartWkpRegularity g r s i K) :
    MemWkp (d := Module.finrank ℝ E) K 2
      (weightedGradCoeffDivLimit (I := I) (M := M) g r s i α P₀ l)
      (chartTargetEuclid (I := I) (M := M) α) := by
  exact (weightedGradCoeffDivLimit_hasWkpBound g r s (fun _ : Unit => i) K α P₀
    (fun _ => h_pou) l).1 ()

omit [CompleteSpace E] in
theorem eigenvectorChartCrossLeftContraction_memWkp
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P₀ : TensorCompIdx (E := E) r s) (K : ℕ)
    (h_pou : eigenvectorResolventChartWkpRegularity g r s i K) :
    MemWkp (d := Module.finrank ℝ E) K 2
      (eigenvectorChartCrossLeftContraction (I := I) (M := M)
        g r s i α P₀)
      (chartTargetEuclid (I := I) (M := M) α) := by
  let e := fun _ : Unit => i
  have h := crossLeftLimitComponent_hasWkpBound g r s e K (fun _ => h_pou) α
  have hs := cutoffWkpBound_closed (I := I) α K
    (fun _ : Unit => eigenvectorCrossLeftWkpControl g r s i α K)
  exact (eigenvectorChartCrossLeftContraction_of_smoothLinearCombination g r s e α P₀ hs h).1 ()

omit [CompleteSpace E] in
theorem eigenvectorChartCrossRightContraction_memWkp
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P₀ : TensorCompIdx (E := E) r s) (K : ℕ)
    (h_pou : eigenvectorResolventChartWkpRegularity g r s i K) :
    MemWkp (d := Module.finrank ℝ E) K 2
      (eigenvectorChartCrossRightContraction (I := I) (M := M)
        g r s i α P₀)
      (chartTargetEuclid (I := I) (M := M) α) := by
  let e := fun _ : Unit => i
  have h := crossRightLimitComponent_hasWkpBound g r s e K
    (fun _ β Q => (h_pou β Q).le_of_le (Nat.le_succ K)) α
  have hs := cutoffWkpBound_closed (I := I) α K
    (fun _ : Unit => eigenvectorCrossRightWkpControl g r s i α K)
  exact (eigenvectorChartCrossRightContraction_of_smoothLinearCombination g r s e α P₀ hs h).1 ()

omit [CompleteSpace E] in
theorem covPrincipalRotationCoeffLimit_memWkp
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P₀ : TensorCompIdx (E := E) r s) (K : ℕ)
    (h_pou : eigenvectorResolventChartWkpRegularity g r s i K) :
    MemWkp (d := Module.finrank ℝ E) K 2
      (covPrincipalRotationCoeffLimit (I := I) (M := M)
        g r s i α P₀)
      (chartTargetEuclid (I := I) (M := M) α) := by
  exact (covPrincipalRotationCoeffLimit_hasWkpBound g r s (fun _ : Unit => i) K α P₀
    (fun _ => h_pou)).1 ()

omit [CompleteSpace E] in
theorem covLowerOrderRotationValueCoeffLimit_memWkp
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P₀ : TensorCompIdx (E := E) r s) (K : ℕ)
    (h_pou : eigenvectorResolventChartWkpRegularity g r s i K) :
    MemWkp (d := Module.finrank ℝ E) K 2
      (covLowerOrderRotationValueCoeffLimit (I := I) (M := M)
        g r s i α P₀)
      (chartTargetEuclid (I := I) (M := M) α) := by
  exact (covLowerOrderRotationValueCoeffLimit_hasWkpBound g r s (fun _ : Unit => i) K α P₀
    (fun _ => h_pou)).1 ()

omit [CompleteSpace E] in
theorem eigenvectorChartWeightedDivergence_memWkp
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P₀ : TensorCompIdx (E := E) r s) (K : ℕ)
    (h_pou : eigenvectorResolventChartWkpRegularity g r s i K) :
    MemWkp (d := Module.finrank ℝ E) K 2
      (eigenvectorChartWeightedDivergence (I := I) (M := M)
        g r s i α P₀)
      (chartTargetEuclid (I := I) (M := M) α) := by
  let e := fun _ : Unit => i
  have h := weightedGradCoeffDivLimit_hasWkpBound g r s e K α P₀ (fun _ => h_pou)
  have hs := pouWkpBound_closed (I := I) α K (fun _ : Unit =>
    eigenvectorComponentLimitWkpNormSum g r s i α K + eigenvectorPartialLimitWkpNormSum g r s i α K)
  exact (eigenvectorChartWeightedDivergence_of_smoothLinearCombination g r s e α P₀ hs h).1 ()

omit [CompleteSpace E] in
theorem eigenvectorChartCrossRightDivergence_memWkp
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P₀ : TensorCompIdx (E := E) r s) (K : ℕ)
    (h_pou : eigenvectorResolventChartWkpRegularity g r s i K) :
    MemWkp (d := Module.finrank ℝ E) K 2
      (eigenvectorChartCrossRightDivergence (I := I) (M := M)
        g r s i α P₀)
      (chartTargetEuclid (I := I) (M := M) α) := by
  let e := fun _ : Unit => i
  have h := crossRightGradCoeffDivLimit_hasWkpBound g r s e α P₀ K (fun _ => h_pou)
  have hs := cutoffWkpBound_closed (I := I) α K (fun _ : Unit =>
    eigenvectorCrossRightLimitWkpNormSum g r s i α K +
      eigenvectorCutoffPartialLimitWkpNormSum g r s i α K)
  exact (eigenvectorChartCrossRightDivergence_of_smoothLinearCombination g r s e α P₀ hs h).1 ()

omit [CompleteSpace E] in
theorem eigenvectorChartRHS_memWkp
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P₀ : TensorCompIdx (E := E) r s) (K : ℕ)
    (h_pou : eigenvectorResolventChartWkpRegularity g r s i K) :
    MemWkp (d := Module.finrank ℝ E) K 2
      (eigenvectorChartRHS (I := I) (M := M) g r s i α P₀)
      (chartTargetEuclid (I := I) (M := M) α) := by
  exact (eigenvectorChartRHS_hasWkpBound g r s (fun _ : Unit => i) α P₀ K
    (fun _ => h_pou)).1 ()

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry

end
