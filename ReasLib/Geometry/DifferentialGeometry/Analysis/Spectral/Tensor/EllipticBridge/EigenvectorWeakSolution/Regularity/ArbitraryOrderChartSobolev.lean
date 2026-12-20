/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.VariationalIdentity.Basic
import ReasLib.Geometry.DifferentialGeometry.Analysis.Elliptic.Regularity.Iterated.VariationalIdentity.Forcing
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.Euclidean.ZeroExtension
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.RightHandSide.Chart.Regularity
open DifferentialGeometry.Analysis.Laplacian.ChartBilinearH1Compl
open DifferentialGeometry.Analysis.Spectral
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
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open DifferentialGeometry.Analysis.Sobolev.Chart
  hiding chartTargetEuclid chartTargetEuclid_isOpen
open DifferentialGeometry.Analysis.Sobolev.Euclidean

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

section MainResults

omit [CompleteSpace E] in
/-- A chart component and its resolvent have the same Sobolev orders.
The two implications use the reciprocal scalings on L². -/
lemma eigenvectorChartComponent_memWkp_iff_resolvent
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) g r s) (N : ℕ)
    (α : M) (P : TensorCompIdx (E := E) r s) :
    MemWkp N 2 (eigenvectorChartComponentFun g r s i α P) (chartTargetEuclid (I := I) α) ↔
    MemWkp N 2 (tensorL2ChartComponent g r s
      (TensorH1ComplToTensorL2 g r s (eigenvectorResolvent g r s i)) α P)
      (chartTargetEuclid (I := I) α) := by
  constructor
  · intro h
    rw [← componentLpLimit_eq_tensorL2ChartComponent]
    exact (h.const_smul_of_ae_eq (by norm_num) (chartTargetEuclid_isOpen (I := I) α)
      i.fst.val (Lp.coeFn_smul i.fst.val _)).1
  · intro h
    exact (eigenvectorVec_pou_memWkp_and_wkpNorm_le g r s i N α P h).1

omit [CompleteSpace E] in
private theorem eigenvector_chartComponent_memWkp_pm
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s) :
    ∀ (m : ℕ) (α : M) (P₀ : TensorCompIdx (E := E) r s),
      MemWkp (d := Module.finrank ℝ E) (m + 2) 2
        (eigenvectorChartComponentFun (I := I) (M := M) g r s i α P₀)
        (chartTargetEuclid (I := I) (M := M) α) := by
  intro m
  induction m with
  | zero =>
      intro α P₀
      obtain ⟨_, _, h⟩ := ChartBilinearH1ComplData.estimate_of_ae_zero_off g α
        (chartCutoffSupport_isCompact α) (chartCutoffSupport_subset_target α)
      exact (h (eigenvectorChartData g r s i α P₀)
        (eigenvectorChartComponentFun_ae_zero_off_chartCutoffSupport g r s i α P₀)).1
  | succ m ih =>
      intro α P₀
      have hp : eigenvectorResolventChartWkpRegularity g r s i (m + 1) :=
        fun β Q => (eigenvectorChartComponent_memWkp_iff_resolvent g r s i _ β Q).mp (ih β Q)
      exact (eigenvectorChartData g r s i α P₀).gain_two
        (eigenvectorChartComponentFun_ae_zero_off_chartCutoffSupport g r s i α P₀)
        (eigenvectorChartRHS_memWkp g r s i α P₀ _ hp)

omit [CompleteSpace E] in
theorem eigenvector_chartComponent_memWkp_arbitrary
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s)
    (k : ℕ) (α : M) (P₀ : TensorCompIdx (E := E) r s) :
    MemWkp (d := Module.finrank ℝ E) k 2
      (eigenvectorChartComponentFun (I := I) (M := M) g r s i α P₀)
      (chartTargetEuclid (I := I) (M := M) α) := by
  have h_pk : MemWkp (d := Module.finrank ℝ E) (k + 2) 2
      (eigenvectorChartComponentFun (I := I) (M := M) g r s i α P₀)
      (chartTargetEuclid (I := I) (M := M) α) :=
    eigenvector_chartComponent_memWkp_pm
      (I := I) (M := M) g r s i k α P₀
  exact MemWkp.le_of_le (d := Module.finrank ℝ E)
    (by omega : k ≤ k + 2) h_pk

end MainResults

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry

end
