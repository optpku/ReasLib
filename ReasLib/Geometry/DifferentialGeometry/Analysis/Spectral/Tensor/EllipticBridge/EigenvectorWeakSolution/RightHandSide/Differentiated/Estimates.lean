/-
Project repository: https://github.com/optpku/ReasLib
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.VariationalIdentity.Basic
import ReasLib.Geometry.DifferentialGeometry.Analysis.Elliptic.Regularity.Iterated.VariationalIdentity.Forcing
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.Euclidean.ZeroExtension
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.RightHandSide.Chart.Regularity
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.EnergyBound.PartitionOfUnitySobolev.ComponentNormComparison
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.RightHandSide.Chart.LpEnergyBound

/-! # Uniform chart bounds for differentiated tensor equations -/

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

open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open DifferentialGeometry.Analysis.Laplacian.ChartBilinearH1Compl
open DifferentialGeometry.Analysis.Sobolev.Chart
  hiding chartTargetEuclid chartTargetEuclid_isOpen
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open DifferentialGeometry.Analysis.Laplacian.TensorRegularity

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

omit [CompleteSpace E] in
/-- The seven terms in the chart equation have the same bound after summing
over tensor slots and the two layers of overlapping coordinate patches. -/
theorem eigenvectorChartRHSWkpControl_hasPolynomialBound
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (α : M) (P₀ : TensorCompIdx (E := E) r s) (K : ℕ)
    {w : TensorEigenIdx (I := I) g r s → ℝ} (hw : ∀ i, 1 ≤ w i)
    (A : TensorEigenIdx (I := I) g r s → ℝ≥0∞) :
    let B := ENNReal.HasPolynomialBound w A
    let N := fun u => iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2 u
      (chartTargetEuclid (I := I) α)
    B (fun i => eigenvectorChartComponentWkpNorm g r s i α P₀ K) →
    (∀ β Q, B (fun i => resolventH1ComplChartWkpNorm g r s i (K + 1) β Q)) →
    (∀ β Q, B (fun i => resolventH1ComplChartWkpNorm g r s i K β Q)) →
    (∀ P k, B (fun i => N (partialLpLimit g r s i α P k))) →
    (∀ P, B (fun i => N (componentLpLimit g r s i α P))) →
    (∀ P, B (fun i => N (crossRightLimitComponent g r s i α P))) →
    (∀ P k, B (fun i => N (cutoffPartialLpLimit g r s i α P k))) →
    B (fun i => eigenvectorChartRHSWkpControl g r s i α P₀ K) := by
  classical
  intro B N he hh hl hp hc hr hk
  have hsum (β : M) : B (fun i => ∑ Q, chartCompNorm g r s i K β Q) :=
    ENNReal.HasPolynomialBound.sum _ (fun Q _ => hh β Q) hw
  unfold eigenvectorChartRHSWkpControl
  refine (((((he.add ?_ hw).add ?_ hw).add ?_ hw).add ?_ hw).add ?_ hw).add ?_ hw
  · unfold eigenvectorCrossLeftWkpControl covGradAggregate
    refine ENNReal.HasPolynomialBound.sum _ (fun β _ => ?_) hw
    exact (hsum β).add (ENNReal.HasPolynomialBound.sum _ (fun γ _ => hsum γ) hw) hw
  · unfold eigenvectorCrossRightWkpControl
    refine ENNReal.HasPolynomialBound.sum _ (fun β _ => ?_) hw
    exact ENNReal.HasPolynomialBound.sum _ (fun Q _ => hl β Q) hw
  · unfold eigenvectorPartialLimitWkpNormSum
    refine ENNReal.HasPolynomialBound.sum _ (fun P _ => ?_) hw
    exact ENNReal.HasPolynomialBound.sum _ (fun k _ => hp P k) hw
  · unfold eigenvectorComponentLimitWkpNormSum
    exact ENNReal.HasPolynomialBound.sum _ (fun P _ => hc P) hw
  · unfold eigenvectorCrossRightLimitWkpNormSum
    exact ENNReal.HasPolynomialBound.sum _ (fun P _ => hr P) hw
  · unfold eigenvectorCutoffPartialLimitWkpNormSum
    refine ENNReal.HasPolynomialBound.sum _ (fun P _ => ?_) hw
    exact ENNReal.HasPolynomialBound.sum _ (fun k _ => hk P k) hw

variable (g : SmoothRiemannianMetric I M) (r s : ℕ)
  (α : M) (P₀ : TensorCompIdx (E := E) r s)

omit [CompleteSpace E]

/-- The undifferentiated component is used at order k. The other terms use
one more derivative, multiplied by the eigenvalue of the resolvent. Keeping
the two scales separate avoids a loss of one spectral power per step. -/
theorem eigenvectorChartRHSWkpControl_of_components (k : ℕ)
    {A B : TensorEigenIdx (I := I) g r s → ℝ≥0∞}
    (hscale : ∀ i, ENNReal.ofReal i.fst.val * B i ≤ A i)
    (h0 : ENNReal.HasPolynomialBound (fun _ => 1) A
      (fun i => eigenvectorChartComponentWkpNorm g r s i α P₀ k))
    (he : ∀ β Q, PouWkpBound (I := I) β (k + 1) B
      (fun i => eigenvectorChartComponentFun g r s i β Q)) :
    ENNReal.HasPolynomialBound (fun _ => 1) A
      (fun i => eigenvectorChartRHSWkpControl g r s i α P₀ k) := by
  have hc (β : M) (Q : TensorCompIdx (E := E) r s) :
      PouWkpBound (I := I) β (k + 1) A
        (fun i => (componentLpLimit g r s i β Q : EuclN → ℝ)) := by
    refine (he β Q).const_mul_of_ae_eq (by norm_num) (chartTargetEuclid_isOpen (I := I) β)
      (fun i => i.fst.val) (fun i => Lp.coeFn_smul i.fst.val _) fun i => ?_
    rw [Real.norm_of_nonneg i.fst.val_pos.le]
    exact hscale i
  have hr (β : M) (Q : TensorCompIdx (E := E) r s) :
      PouWkpBound (I := I) β (k + 1) A (fun i => (tensorL2ChartComponent g r s
        (TensorH1ComplToTensorL2 g r s (eigenvectorResolvent g r s i)) β Q : EuclN → ℝ)) := by
    simpa only [componentLpLimit_eq_tensorL2ChartComponent] using hc β Q
  have hx (P : TensorCompIdx (E := E) r s) :
      CutoffWkpBound (I := I) α (k + 1) A
        (fun i => (crossRightLimitComponent g r s i α P : EuclN → ℝ)) :=
    tensorL2ChartComponentCutoff_hasWkpBound g r s
      (fun i => TensorH1ComplToTensorL2 g r s (eigenvectorResolvent g r s i)) α P (k + 1) A
      (fun i β Q => (hr β Q).1 i) (fun β _ Q => (hr β Q).2.2)
  refine eigenvectorChartRHSWkpControl_hasPolynomialBound g r s α P₀ k (fun _ => le_rfl) A
    h0 (fun β Q => (hr β Q).2.2)
    (fun β Q => ((hr β Q).le_order (Nat.le_succ k)).2.2) ?_
    (fun P => ((hc α P).le_order (Nat.le_succ k)).2.2)
    (fun P => ((hx P).le_order (Nat.le_succ k)).2.2) ?_
  · intro P l
    exact ((hc α P).weakPartial (by norm_num) (chartTargetEuclid_isOpen (I := I) α)
      (chartCutoffSupport_isCompact (I := I) α).isClosed (fun i => Lp.memLp _)
      (fun i => partialLpLimit_hasWeakPartialDeriv g r s i α P l)).2.2
  · intro P l
    exact ((hx P).weakPartial (by norm_num) (chartTargetEuclid_isOpen (I := I) α)
      (cutoffChartKernelEuclid_isCompact (I := I) α).isClosed (fun i => Lp.memLp _)
      (fun i => cutoffPartialLpLimit_hasWeakPartialDeriv g r s i α P l)).2.2


/-- Growth of a differentiated source is controlled by the original
forcing and the single highest chart norm. No spectral factor is lost
in the iteration. -/
theorem eigenvectorChartRHSDiff_hasWkpBound
    (m K : ℕ) (l : Fin m → Fin (Module.finrank ℝ E))
    {w : TensorEigenIdx (I := I) g r s → ℝ} (hw : ∀ i, 1 ≤ w i)
    (A : TensorEigenIdx (I := I) g r s → ℝ≥0∞)
    (hpou : ∀ i, eigenvectorResolventChartWkpRegularity g r s i (K + m))
    (hbase : ENNReal.HasPolynomialBound w A (fun i => ENNReal.ofReal i.fst.val⁻¹ *
      eigenvectorChartRHSWkpControl g r s i α P₀ (K + m)))
    (he : ENNReal.HasPolynomialBound w A
      (fun i => eigenvectorChartComponentWkpNorm g r s i α P₀ (K + m + 1))) :
    HasWkpBound K 2 (chartTargetEuclid (I := I) α) (chartCutoffSupport (I := I) α)
      w A (fun i => iteratedChartSource g α (eigenvectorChartComponentFun g r s i α P₀)
      (eigenvectorChartRHS g r s i α P₀) m l) := by
  have h := eigenvectorChartRHS_hasWkpBound g r s id α P₀ (K + m) hpou
  obtain ⟨C, hC, hc⟩ := h.2.2.uniform
  exact iteratedChartSource_hasWkpBound g α (k := K) l hw (A := A)
    (u := fun i => eigenvectorChartComponentFun g r s i α P₀)
    (f := fun i => eigenvectorChartRHS g r s i α P₀)
    ⟨fun i => eigenvectorVec_pou_memWkp g r s i _ (hpou i) α P₀,
     fun i => eigenvectorChartComponentFun_ae_zero_off_chartCutoffSupport g r s i α P₀,
     he⟩
    ⟨h.1, fun i => (eigenvectorChartData g r s i α P₀).fChart_ae_zero_on
      (chartTarget_sdiff_cutoff_isOpen (I := I) α) sdiff_subset
      (eigenvectorChartComponentFun_ae_zero_off_chartCutoffSupport g r s i α P₀),
     (hbase.const_mul hC).mono hc⟩

/-- The weighted L² version, uniform in the eigenmode for each direction. -/
theorem eigenvectorChartRHSDiff_weighted
    {m : ℕ} (δ : Fin m → Fin (Module.finrank ℝ E))
    {w : TensorEigenIdx (I := I) (M := M) g r s → ℝ} (hw : ∀ i, 1 ≤ w i)
    (A : TensorEigenIdx (I := I) (M := M) g r s → ℝ≥0∞)
    (hpou : ∀ i, eigenvectorResolventChartWkpRegularity g r s i m)
    (hbase : ENNReal.HasPolynomialBound w A (fun i => ENNReal.ofReal i.fst.val⁻¹ *
      eigenvectorChartRHSWkpControl g r s i α P₀ m))
    (he : ENNReal.HasPolynomialBound w A
      (fun i => eigenvectorChartComponentWkpNorm g r s i α P₀ (m + 1))) :
    ENNReal.HasPolynomialBound w A (fun i => eLpNorm
      (iteratedChartSource g α (eigenvectorChartComponentFun g r s i α P₀)
      (eigenvectorChartRHS g r s i α P₀) m δ) 2
        ((chartPulledWeightedMeasure g α).restrict (chartTargetEuclid (I := I) α))) := by
  have h := eigenvectorChartRHSDiff_hasWkpBound g r s α P₀ m 0 δ hw A
  rw [zero_add] at h
  have h' := h hpou hbase he
  obtain ⟨C, hC, hc⟩ := eLpNorm_euclideanChartMeasure_le_of_ae_zero_off (F := ℝ)
    g α (chartCutoffSupport_isCompact α) (chartCutoffSupport_subset_target α) 2
  refine (h'.2.2.const_mul hC.le).mono fun i => ?_
  rw [wkpNorm_zero]
  exact hc _ ((ae_restrict_sdiff_iff (chartCutoffSupport_measurableSet (I := I) α)).mp (h'.2.1 i))

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry

end
