/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.CovariantDerivative.PartitionOfUnityChartComponent
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.ChartSobolevFamily
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.PouComponentBound.CutoffChartComponentMemWkp
import ReasLib.Geometry.DifferentialGeometry.Analysis.Elliptic.TensorRegularity.Bootstrap.BootstrapSource
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.Cutoff.ChartComponentSobolevBounds
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Curvature

noncomputable section


open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal NNReal BigOperators Matrix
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
lemma eigenvectorVec_pou_memWkp_and_wkpNorm_le
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s) (N : ℕ)
    (β : M) (Q : TensorCompIdx (E := E) r s)
    (h_res : MemWkp (d := Module.finrank ℝ E) N 2
      (fun y => ((tensorL2ChartComponent (I := I) (M := M) g r s
          (TensorH1ComplToTensorL2 (I := I) (M := M) g r s
            (eigenvectorResolvent (I := I) (M := M) g r s i))
          β Q : Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) : EuclN → ℝ) y)
      (chartTargetEuclid (I := I) (M := M) β)) :
    MemWkp (d := Module.finrank ℝ E) N 2
        (fun y => ((tensorL2ChartComponent (I := I) (M := M) g r s
            (tensorResolventEigenbasisVec (I := I) (M := M)
              (tensorResolventL2_isCompactOperator (I := I) (M := M)
                g r s) i) β Q :
            Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) : EuclN → ℝ) y)
        (chartTargetEuclid (I := I) (M := M) β) ∧
      iteratedWeakSobolevNorm (d := Module.finrank ℝ E) N 2
          (fun y => ((tensorL2ChartComponent (I := I) (M := M) g r s
              (tensorResolventEigenbasisVec (I := I) (M := M)
                (tensorResolventL2_isCompactOperator (I := I) (M := M)
                  g r s) i) β Q :
              Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) : EuclN → ℝ) y)
          (chartTargetEuclid (I := I) (M := M) β)
        ≤ ENNReal.ofReal ‖(i.fst.val)⁻¹‖ *
          iteratedWeakSobolevNorm (d := Module.finrank ℝ E) N 2
            (fun y => ((tensorL2ChartComponent (I := I) (M := M) g r s
                (TensorH1ComplToTensorL2 (I := I) (M := M) g r s
                  (eigenvectorResolvent (I := I) (M := M) g r s i))
                β Q : Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) :
                EuclN → ℝ) y)
            (chartTargetEuclid (I := I) (M := M) β) := by
  rw [eigenvector_chartComponent_eq (I := I) g r s i β Q]
  obtain ⟨hm, he⟩ := h_res.const_smul_of_ae_eq (by norm_num) (chartTargetEuclid_isOpen (I := I) β)
    (i.fst.val)⁻¹ (Lp.coeFn_smul (i.fst.val)⁻¹ _)
  exact ⟨hm, he.le⟩

open DifferentialGeometry.Analysis.Spectral in
omit [CompleteSpace E] in
lemma eigenvectorVec_pou_memWkp
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s) (N : ℕ)
    (h_pou_phi : ∀ (β : M) (Q : TensorCompIdx (E := E) r s),
      MemWkp (d := Module.finrank ℝ E) N 2
        (fun y => ((tensorL2ChartComponent (I := I) (M := M) g r s
            (TensorH1ComplToTensorL2 (I := I) (M := M) g r s
              (eigenvectorResolvent (I := I) (M := M) g r s i))
            β Q : Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) : EuclN → ℝ) y)
        (chartTargetEuclid (I := I) (M := M) β))
    (β : M) (Q : TensorCompIdx (E := E) r s) :
    MemWkp (d := Module.finrank ℝ E) N 2
      (fun y => ((tensorL2ChartComponent (I := I) (M := M) g r s
          (tensorResolventEigenbasisVec (I := I) (M := M)
            (tensorResolventL2_isCompactOperator (I := I) (M := M) g r s)
            i) β Q :
          Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) : EuclN → ℝ) y)
      (chartTargetEuclid (I := I) (M := M) β) := by
  exact (eigenvectorVec_pou_memWkp_and_wkpNorm_le (I := I) g r s i N β Q (h_pou_phi β Q)).1

def chartCompNorm
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s) (K : ℕ)
    (β' : M) (Q : TensorCompIdx (E := E) r s) : ℝ≥0∞ :=
  resolventH1ComplChartWkpNorm (I := I) g r s i (K + 1) β' Q

def covGradAggregate
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s) (K : ℕ) (β : M) : ℝ≥0∞ :=
  (∑ Q : TensorCompIdx (E := E) r s,
      chartCompNorm (I := I) (M := M) g r s i K β Q)
    + ∑ β' ∈ transportChartCenters (I := I) (M := M) β,
        ∑ Q : TensorCompIdx (E := E) r s,
          chartCompNorm (I := I) (M := M) g r s i K β' Q

omit [CompleteSpace E] in
lemma chartCompNorm_center_le_covGradAggregate
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s) (K : ℕ)
    (β : M) (Q : TensorCompIdx (E := E) r s) :
    chartCompNorm (I := I) (M := M) g r s i K β Q
      ≤ covGradAggregate (I := I) (M := M) g r s i K β := by
  classical
  refine le_trans ?_ le_self_add
  exact Finset.single_le_sum
    (f := fun Q' : TensorCompIdx (E := E) r s =>
      chartCompNorm (I := I) (M := M) g r s i K β Q')
    (fun _ _ => zero_le) (Finset.mem_univ Q)

omit [CompleteSpace E] in
lemma chartCompNorm_transport_le_covGradAggregate
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s) (K : ℕ)
    {β β' : M} (hβ' : β' ∈ transportChartCenters (I := I) (M := M) β)
    (Q : TensorCompIdx (E := E) r s) :
    chartCompNorm (I := I) (M := M) g r s i K β' Q
      ≤ covGradAggregate (I := I) (M := M) g r s i K β := by
  classical
  refine le_trans ?_ le_add_self
  refine le_trans ?_
    (Finset.single_le_sum
      (f := fun β'' : M =>
        ∑ Q' : TensorCompIdx (E := E) r s,
          chartCompNorm (I := I) (M := M) g r s i K β'' Q')
      (fun _ _ => zero_le) hβ')
  exact Finset.single_le_sum
    (f := fun Q' : TensorCompIdx (E := E) r s =>
      chartCompNorm (I := I) (M := M) g r s i K β' Q')
    (fun _ _ => zero_le) (Finset.mem_univ Q)

section Families

variable {J : Type*} (g : SmoothRiemannianMetric I M) (r s : ℕ)

omit [CompleteSpace E] in
/-- A common estimate on each of the transported components gives one on
the cutoff component. It suffices to bound terms from the charts meeting the cutoff. -/
theorem tensorL2ChartComponentCutoff_hasWkpBound (u : J → TensorL2 r s g)
    (α : M) (P : TensorCompIdx (E := E) r s) (K : ℕ) (A : J → ℝ≥0∞)
    (hu : ∀ j β Q, MemWkp K 2 (tensorL2ChartComponent (I := I) g r s (u j) β Q)
      (chartTargetEuclid (I := I) β))
    (hA : ∀ β ∈ transportChartCenters (I := I) α, ∀ Q,
      ENNReal.HasPolynomialBound (fun _ => 1) A (fun j =>
        iteratedWeakSobolevNorm K 2 (tensorL2ChartComponent (I := I) g r s (u j) β Q)
          (chartTargetEuclid (I := I) β))) :
    CutoffWkpBound (I := I) α K A
      (fun j => (tensorL2ChartComponentCutoff (I := I) g r s (u j) α P : EuclN → ℝ)) := by
  obtain ⟨C, hC, h⟩ :=
    wkpNorm_tensorL2ChartComponentCutoff_le_of_pou_uniform (I := I) g r s α P K
  refine HasWkpBound.of_bound (chartTargetEuclid_isOpen (I := I) α)
    (cutoffChartKernelEuclid_isCompact (I := I) α)
    (fun j => tensorL2ChartComponentCutoff_memWkp_of_pou (I := I) g r s (u j) α P K (hu j))
    (fun j => tensorL2ChartComponentCutoff_ae_zero_off_cutoffChartKernelEuclid
      (I := I) g r s (u j) α P) ?_
  have hsum : ENNReal.HasPolynomialBound (fun _ => 1) A
      (fun j => ∑ β ∈ transportChartCenters (I := I) α,
        ∑ Q, iteratedWeakSobolevNorm K 2 (tensorL2ChartComponent (I := I) g r s (u j) β Q)
          (chartTargetEuclid (I := I) β)) := by
    refine ENNReal.HasPolynomialBound.sum _ (fun β hβ => ?_) (fun _ => le_rfl)
    exact ENNReal.HasPolynomialBound.sum _ (fun Q _ => hA β hβ Q) (fun _ => le_rfl)
  exact (hsum.const_mul hC).mono fun j => h (u j) (hu j)

/-- The scale common to the three terms of the covariant derivative before
cancelling the resolvent eigenvalue. -/
abbrev scaledCovGradAggregate (i : TensorEigenIdx (I := I) g r s) (K : ℕ) (β : M) :=
  ENNReal.ofReal (i.fst.val)⁻¹ * covGradAggregate (I := I) g r s i K β

omit [CompleteSpace E] in
theorem eigenvectorVec_pou_hasWkpBound (idxOf : J → TensorEigenIdx (I := I) g r s) (K : ℕ)
    (h : ∀ j, eigenvectorResolventChartWkpRegularity (I := I) g r s (idxOf j) K)
    (β : M) (Q : TensorCompIdx (E := E) r s) :
    PouWkpBound (I := I) β (K + 1) (fun j => scaledCovGradAggregate g r s (idxOf j) K β)
      (fun j => (tensorL2ChartComponent (I := I) g r s
        (tensorResolventEigenbasisVec (tensorResolventL2_isCompactOperator g r s) (idxOf j))
        β Q : EuclN → ℝ)) := by
  have hb := fun j => eigenvectorVec_pou_memWkp_and_wkpNorm_le (I := I) g r s
    (idxOf j) (K + 1) β Q (h j β Q)
  refine HasWkpBound.of_le (chartTargetEuclid_isOpen (I := I) β) (chartCutoffSupport_isCompact (I := I) β)
    (fun j => (hb j).1) (fun j => tensorL2ChartComponent_ae_zero_off_chartCutoffSupport
      (I := I) g r s _ β Q) fun j => ?_
  refine (hb j).2.trans ?_
  rw [Real.norm_of_nonneg (inv_nonneg.mpr (idxOf j).fst.val_pos.le)]
  exact mul_le_mul_right (chartCompNorm_center_le_covGradAggregate g r s (idxOf j) K β Q) _

end Families

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry

end
