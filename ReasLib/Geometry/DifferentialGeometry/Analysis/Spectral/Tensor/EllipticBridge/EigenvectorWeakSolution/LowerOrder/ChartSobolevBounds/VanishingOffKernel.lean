/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.Cross.RotationSobolevBounds
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.LowerOrder.ChartSobolevBounds.ProductSum
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Bundle Manifold MeasureTheory Set Filter Topology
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
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
  hiding chartTargetEuclid chartTargetEuclid_isOpen
open DifferentialGeometry.Analysis.Laplacian.ChartBilinearH1Compl

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

section

variable (g : SmoothRiemannianMetric I M) (r s : ℕ)
  (i : TensorEigenIdx (I := I) g r s) (α : M) (P : TensorCompIdx (E := E) r s)

omit [CompleteSpace E] in
lemma componentLpLimit_eq_tensorL2ChartComponent :
    componentLpLimit (I := I) g r s i α P =
      tensorL2ChartComponent (I := I) g r s
        (TensorH1ComplToTensorL2 g r s (eigenvectorResolvent g r s i)) α P := by
  unfold componentLpLimit
  rw [eigenvector_chartComponent_eq, smul_smul, mul_inv_cancel₀ i.fst.val_ne_zero, one_smul]

omit [CompleteSpace E] in
lemma partialLpLimit_hasWeakPartialDeriv (k : Fin (Module.finrank ℝ E)) :
    DeGiorgi.HasWeakPartialDeriv k (partialLpLimit (I := I) g r s i α P k)
      (componentLpLimit (I := I) g r s i α P) (chartTargetEuclid (I := I) α) := by
  refine DeGiorgi.HasWeakPartialDeriv.lp_const_smul
    (g := eigenvectorChartPartialLp (I := I) g r s i α P k)
    (f := tensorL2ChartComponent (I := I) g r s
      (tensorResolventEigenbasisVec (tensorResolventL2_isCompactOperator g r s) i) α P)
    ?_ i.fst.val
  exact eigenvectorChartWeakPartial_hasWeakPartialDeriv g r s i α P k

omit [CompleteSpace E] in
lemma crossRightLimitComponent_eq_smul :
    crossRightLimitComponent (I := I) g r s i α P =
      i.fst.val • tensorL2ChartComponentCutoff (I := I) g r s
        (tensorResolventEigenbasisVec (tensorResolventL2_isCompactOperator g r s) i) α P := by
  rw [eigenvector_eq_resolvent_smul, ← tensorL2ChartComponentCutoffCLM_apply, map_smul,
    smul_smul, mul_inv_cancel₀ i.fst.val_ne_zero, one_smul]
  rfl

omit [CompleteSpace E] in
lemma cutoffPartialLpLimit_hasWeakPartialDeriv (k : Fin (Module.finrank ℝ E)) :
    DeGiorgi.HasWeakPartialDeriv k (cutoffPartialLpLimit (I := I) g r s i α P k)
      (crossRightLimitComponent (I := I) g r s i α P) (chartTargetEuclid (I := I) α) := by
  rw [crossRightLimitComponent_eq_smul]
  refine DeGiorgi.HasWeakPartialDeriv.lp_const_smul
    (g := eigenvectorCutoffChartPartialLp (I := I) g r s i α P k)
    (f := tensorL2ChartComponentCutoff (I := I) g r s
      (tensorResolventEigenbasisVec (tensorResolventL2_isCompactOperator g r s) i) α P)
    ?_ i.fst.val
  exact eigenvectorCutoffChartPartialLp_hasWeakPartialDeriv g r s i α P k

end

omit [CompleteSpace E] in
lemma eigenvectorCutoffChartComponent_memW1p
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P : TensorCompIdx (E := E) r s) :
    DeGiorgi.MemW1p (d := Module.finrank ℝ E) 2
      (fun y => ((tensorL2ChartComponentCutoff (I := I) (M := M) g r s
          (tensorResolventEigenbasisVec (I := I) (M := M)
            (tensorResolventL2_isCompactOperator (I := I) (M := M) g r s)
            i) α P :
          Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) y)
      (chartTargetEuclid (I := I) (M := M) α) := by
  classical
  refine ⟨Lp.memLp _, fun k => ?_⟩
  refine ⟨((eigenvectorCutoffChartPartialLp (I := I) (M := M)
      g r s i α P k :
      Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ),
    Lp.memLp _, ?_⟩
  exact eigenvectorCutoffChartPartialLp_hasWeakPartialDeriv
    (I := I) (M := M) g r s i α P k

omit [CompleteSpace E] in
lemma cutoffPartialLpLimit_ae_zero_off_cutoffChartKernelEuclid
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P : TensorCompIdx (E := E) r s)
    (k : Fin (Module.finrank ℝ E)) :
    ∀ᵐ y ∂((volume : Measure EuclN).restrict
        (chartTargetEuclid (I := I) (M := M) α)),
      y ∉ cutoffChartKernelEuclid (I := I) (M := M) α →
        ((cutoffPartialLpLimit (I := I) (M := M) g r s i α P k :
          Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) y = 0 := by
  exact (cutoffPartialLpLimit_hasWeakPartialDeriv g r s i α P k).ae_zero_off
    (chartTargetEuclid_isOpen (I := I) α) (cutoffChartKernelEuclid_isCompact (I := I) α).isClosed
    ((Lp.memLp _).locallyIntegrable (by norm_num))
    (tensorL2ChartComponentCutoff_ae_zero_off_cutoffChartKernelEuclid (I := I) g r s _ α P)

omit [CompleteSpace E] in
theorem eigenvectorChartComponentFun_memWkp
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P₀ : TensorCompIdx (E := E) r s) (K : ℕ)
    (h_pou : ∀ (β : M) (Q : TensorCompIdx (E := E) r s),
      MemWkp (d := Module.finrank ℝ E) (K + 1) 2
        (fun y => ((tensorL2ChartComponent (I := I) (M := M) g r s
            (TensorH1ComplToTensorL2 (I := I) (M := M) g r s
              (eigenvectorResolvent (I := I) (M := M) g r s i))
            β Q : Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) : EuclN → ℝ) y)
        (chartTargetEuclid (I := I) (M := M) β)) :
    MemWkp (d := Module.finrank ℝ E) K 2
      (eigenvectorChartComponentFun (I := I) (M := M) g r s i α P₀)
      (chartTargetEuclid (I := I) (M := M) α) := by
  unfold eigenvectorChartComponentFun
  exact (eigenvectorVec_pou_memWkp (I := I) (M := M) g r s i (K + 1)
    h_pou α P₀).le_of_le (Nat.le_succ K)

omit [CompleteSpace E] in
theorem crossLeftLimitComponent_memWkp
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P : TensorCompIdx (E := E) r (s + 1)) (K : ℕ)
    (h_pou : ∀ (β : M) (Q : TensorCompIdx (E := E) r s),
      MemWkp (d := Module.finrank ℝ E) (K + 1) 2
        (fun y => ((tensorL2ChartComponent (I := I) (M := M) g r s
            (TensorH1ComplToTensorL2 (I := I) (M := M) g r s
              (eigenvectorResolvent (I := I) (M := M) g r s i))
            β Q : Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) : EuclN → ℝ) y)
        (chartTargetEuclid (I := I) (M := M) β)) :
    MemWkp (d := Module.finrank ℝ E) K 2
      (fun y => ((crossLeftLimitComponent (I := I) (M := M)
          g r s i α P :
        Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) y)
      (chartTargetEuclid (I := I) (M := M) α) := by
  exact (crossLeftLimitComponent_hasWkpBound g r s (fun _ : Unit => i) K
    (fun _ => h_pou) α P).1 ()

omit [CompleteSpace E] in
theorem crossRightLimitComponent_memWkp
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P : TensorCompIdx (E := E) r s) (K : ℕ)
    (h_pou : ∀ (β : M) (Q : TensorCompIdx (E := E) r s),
      MemWkp (d := Module.finrank ℝ E) (K + 1) 2
        (fun y => ((tensorL2ChartComponent (I := I) (M := M) g r s
            (TensorH1ComplToTensorL2 (I := I) (M := M) g r s
              (eigenvectorResolvent (I := I) (M := M) g r s i))
            β Q : Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) : EuclN → ℝ) y)
        (chartTargetEuclid (I := I) (M := M) β)) :
    MemWkp (d := Module.finrank ℝ E) K 2
      (fun y => ((crossRightLimitComponent (I := I) (M := M)
          g r s i α P :
        Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) y)
      (chartTargetEuclid (I := I) (M := M) α) := by
  exact (crossRightLimitComponent_hasWkpBound g r s (fun _ : Unit => i) K
    (fun _ β Q => (h_pou β Q).le_of_le (Nat.le_succ K)) α P).1 ()

omit [CompleteSpace E] in
lemma componentLpLimit_memWkp
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P : TensorCompIdx (E := E) r s) (K : ℕ)
    (h_pou : ∀ (β : M) (Q : TensorCompIdx (E := E) r s),
      MemWkp (d := Module.finrank ℝ E) (K + 1) 2
        (fun y => ((tensorL2ChartComponent (I := I) (M := M) g r s
            (TensorH1ComplToTensorL2 (I := I) (M := M) g r s
              (eigenvectorResolvent (I := I) (M := M) g r s i))
            β Q : Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) : EuclN → ℝ) y)
        (chartTargetEuclid (I := I) (M := M) β)) :
    MemWkp (d := Module.finrank ℝ E) K 2
      (fun y => ((componentLpLimit (I := I) (M := M) g r s i α P :
        Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) y)
      (chartTargetEuclid (I := I) (M := M) α) := by
  rw [componentLpLimit_eq_tensorL2ChartComponent]
  exact (h_pou α P).le_of_le (Nat.le_succ K)

omit [CompleteSpace E] in
lemma componentLpLimit_ae_zero_off_chartCutoffSupport
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P : TensorCompIdx (E := E) r s) :
    ∀ᵐ y ∂(chartLebesgueMeasure (I := I) (M := M) α),
      y ∉ chartCutoffSupport (I := I) (M := M) α →
        ((componentLpLimit (I := I) (M := M) g r s i α P :
          Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) y = 0 := by
  rw [componentLpLimit_eq_tensorL2ChartComponent]
  exact tensorL2ChartComponent_ae_zero_off_chartCutoffSupport (I := I) g r s _ α P

omit [CompleteSpace E] in
lemma partialLpLimit_memWkp
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P : TensorCompIdx (E := E) r s)
    (k : Fin (Module.finrank ℝ E)) (K : ℕ)
    (h_pou : ∀ (β : M) (Q : TensorCompIdx (E := E) r s),
      MemWkp (d := Module.finrank ℝ E) (K + 1) 2
        (fun y => ((tensorL2ChartComponent (I := I) (M := M) g r s
            (TensorH1ComplToTensorL2 (I := I) (M := M) g r s
              (eigenvectorResolvent (I := I) (M := M) g r s i))
            β Q : Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) : EuclN → ℝ) y)
        (chartTargetEuclid (I := I) (M := M) β)) :
    MemWkp (d := Module.finrank ℝ E) K 2
      (fun y => ((partialLpLimit (I := I) (M := M) g r s i α P k :
        Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) y)
      (chartTargetEuclid (I := I) (M := M) α) := by
  have hu := h_pou α P
  rw [← componentLpLimit_eq_tensorL2ChartComponent] at hu
  exact hu.mem_of_hasWeakPartialDeriv (by norm_num) (chartTargetEuclid_isOpen (I := I) α)
    ((Lp.memLp _).locallyIntegrable (by norm_num)) (partialLpLimit_hasWeakPartialDeriv g r s i α P k)

omit [CompleteSpace E] in
lemma partialLpLimit_ae_zero_off (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) g r s) (α : M) (P : TensorCompIdx (E := E) r s)
    (k : Fin (Module.finrank ℝ E)) :
    ∀ᵐ y ∂chartLebesgueMeasure (I := I) α,
      y ∉ chartCutoffSupport (I := I) α → (partialLpLimit g r s i α P k : EuclN → ℝ) y = 0 :=
  (partialLpLimit_hasWeakPartialDeriv g r s i α P k).ae_zero_off
    (chartTargetEuclid_isOpen (I := I) α) (chartCutoffSupport_isCompact (I := I) α).isClosed
    ((Lp.memLp _).locallyIntegrable (by norm_num))
    (componentLpLimit_ae_zero_off_chartCutoffSupport g r s i α P)

omit [CompleteSpace E] in
@[deprecated_arg h_pou _h_pou (since := "2026-12-15")]
lemma partialLpLimit_ae_zero_off_chartCutoffSupport
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P : TensorCompIdx (E := E) r s)
    (k : Fin (Module.finrank ℝ E)) (K : ℕ)
    (_h_pou : ∀ (β : M) (Q : TensorCompIdx (E := E) r s),
      MemWkp (d := Module.finrank ℝ E) (K + 1) 2
        (fun y => ((tensorL2ChartComponent (I := I) (M := M) g r s
            (TensorH1ComplToTensorL2 (I := I) (M := M) g r s
              (eigenvectorResolvent (I := I) (M := M) g r s i))
            β Q : Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) : EuclN → ℝ) y)
        (chartTargetEuclid (I := I) (M := M) β)) :
    ∀ᵐ y ∂(chartLebesgueMeasure (I := I) (M := M) α),
      y ∉ chartCutoffSupport (I := I) (M := M) α →
        ((partialLpLimit (I := I) (M := M) g r s i α P k :
          Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) y = 0 := by
  exact partialLpLimit_ae_zero_off g r s i α P k

omit [CompleteSpace E] in
theorem cutoffPartialLpLimit_memWkp
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P : TensorCompIdx (E := E) r s)
    (k : Fin (Module.finrank ℝ E)) (K : ℕ)
    (h_pou : ∀ (β : M) (Q : TensorCompIdx (E := E) r s),
      MemWkp (d := Module.finrank ℝ E) (K + 1) 2
        (fun y => ((tensorL2ChartComponent (I := I) (M := M) g r s
            (TensorH1ComplToTensorL2 (I := I) (M := M) g r s
              (eigenvectorResolvent (I := I) (M := M) g r s i))
            β Q : Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) : EuclN → ℝ) y)
        (chartTargetEuclid (I := I) (M := M) β)) :
    MemWkp (d := Module.finrank ℝ E) K 2
      (fun y => ((cutoffPartialLpLimit (I := I) (M := M)
        g r s i α P k :
        Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) y)
      (chartTargetEuclid (I := I) (M := M) α) := by
  have hu := (crossRightLimitComponent_hasWkpBound g r s (fun _ : Unit => i) (K + 1)
    (fun _ => h_pou) α P).1 ()
  exact hu.mem_of_hasWeakPartialDeriv (by norm_num) (chartTargetEuclid_isOpen (I := I) α)
    ((Lp.memLp _).locallyIntegrable (by norm_num))
    (cutoffPartialLpLimit_hasWeakPartialDeriv g r s i α P k)

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry

end
