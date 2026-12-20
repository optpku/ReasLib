/-
Integration reference: https://github.com/qinz1yang/differential-geometry
Project repository: https://github.com/optpku/ReasLib
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.EnergyBound.WeightedIntegrability
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.Euclidean.Multiplication.Families

/-! # Sobolev estimates in a chart

The partition of unity and the auxiliary cutoff have nested compact supports.
On the smaller support even a multiplier truncated to the support is admissible.
Both kinds of estimates can then be added on the larger support.
-/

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
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2

open DifferentialGeometry.Tensor.TensorRSRiemannian
open DifferentialGeometry.TensorRSNabla
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open DifferentialGeometry.Analysis.Laplacian.TensorRegularity
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
  hiding chartTargetEuclid chartTargetEuclid_isOpen
open DifferentialGeometry.Analysis.Laplacian.ChartBilinearH1Compl

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))


variable {J : Type*}

omit [I.Boundaryless] in
lemma chartCutoffSupport_subset_cutoffChartKernelEuclid (α : M) :
    chartCutoffSupport (I := I) α ⊆ cutoffChartKernelEuclid (I := I) α := by
  refine Set.image_mono (Set.image_mono fun x hx => subset_tsupport _ ?_)
  exact (chartKernelCutoff_eqOn_one (I := I) α hx).trans_ne one_ne_zero

/-- A common chart Sobolev bound with the support of a partition function. -/
abbrev PouWkpBound (α : M) (k : ℕ) (A : J → ℝ≥0∞) :=
  HasWkpBound k 2 (chartTargetEuclid (I := I) α) (chartCutoffSupport (I := I) α) (fun _ => 1) A

/-- A common chart Sobolev bound with the support of the auxiliary cutoff. -/
abbrev CutoffWkpBound (α : M) (k : ℕ) (A : J → ℝ≥0∞) :=
  HasWkpBound k 2 (chartTargetEuclid (I := I) α)
    (cutoffChartKernelEuclid (I := I) α) (fun _ => 1) A

theorem pouWkpBound_closed (α : M) (k : ℕ) (A : J → ℝ≥0∞) :
    IsClosedUnderSmoothLinearCombinations (chartTargetEuclid (I := I) α)
      (PouWkpBound (I := I) α k A) :=
  isClosedUnderSmoothLinearCombinations_wkp k (by norm_num) (by norm_num)
    (chartTargetEuclid_isOpen (I := I) α) (chartCutoffSupport_isCompact (I := I) α)
    (chartCutoffSupport_subset_target (I := I) α) (fun _ => le_rfl) A

theorem cutoffWkpBound_closed (α : M) (k : ℕ) (A : J → ℝ≥0∞) :
    IsClosedUnderSmoothLinearCombinations (chartTargetEuclid (I := I) α)
      (CutoffWkpBound (I := I) α k A) :=
  isClosedUnderSmoothLinearCombinations_wkp k (by norm_num) (by norm_num)
    (chartTargetEuclid_isOpen (I := I) α) (cutoffChartKernelEuclid_isCompact (I := I) α)
    (cutoffChartKernelEuclid_subset_chartTargetEuclid (I := I) α) (fun _ => le_rfl) A

theorem PouWkpBound.indicator_mul {α : M} {k : ℕ} {A : J → ℝ≥0∞}
    {a : EuclN → ℝ} (ha : ContDiffOn ℝ (⊤ : ℕ∞) a (chartTargetEuclid (I := I) α))
    {f : J → EuclN → ℝ} (hf : PouWkpBound (I := I) α k A f) :
    PouWkpBound (I := I) α k A (fun i x => (chartCutoffSupport (I := I) α).indicator a x * f i x) :=
  hf.mul_of_eqOn (by norm_num) (by norm_num) (chartTargetEuclid_isOpen (I := I) α)
    (chartCutoffSupport_isCompact (I := I) α) (chartCutoffSupport_subset_target (I := I) α)
    ha (fun _ hx => (Set.indicator_of_mem hx a).symm)

variable [NeZero (Module.finrank ℝ E)]

def eigenvectorResolventChartWkpRegularity
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s) (K : ℕ) : Prop :=
  ∀ (β : M) (Q : TensorCompIdx (E := E) r s),
    MemWkp (d := Module.finrank ℝ E) (K + 1) 2
      (fun y => ((tensorL2ChartComponent (I := I) (M := M) g r s
          (TensorH1ComplToTensorL2 (I := I) (M := M) g r s
            (eigenvectorResolvent (I := I) (M := M) g r s i))
          β Q : Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) : EuclN → ℝ) y)
      (chartTargetEuclid (I := I) (M := M) β)


variable (g : SmoothRiemannianMetric I M) (r s : ℕ)
  (i : TensorEigenIdx (I := I) (M := M) g r s)

def resolventH1ComplChartWkpNorm (N : ℕ) (β : M)
    (Q : TensorCompIdx (E := E) r s) : ℝ≥0∞ :=
  iteratedWeakSobolevNorm (d := Module.finrank ℝ E) N 2
    (fun y => ((tensorL2ChartComponent (I := I) (M := M) g r s
        (TensorH1ComplToTensorL2 (I := I) (M := M) g r s
          (eigenvectorResolvent (I := I) (M := M) g r s i))
        β Q : Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) : EuclN → ℝ) y)
    (chartTargetEuclid (I := I) (M := M) β)


end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry

end
