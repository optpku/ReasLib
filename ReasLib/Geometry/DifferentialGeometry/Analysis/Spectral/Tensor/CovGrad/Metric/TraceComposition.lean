/-
Integration reference: https://github.com/qinz1yang/differential-geometry
Project repository: https://github.com/optpku/ReasLib
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.TensorHilbert.CovariantJet.Basic
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.ConnectionDifference.MetricComparisonEndomorphismJetBounds
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Metric.CometricDoubleTrace

open DifferentialGeometry.Tensor.Multilinear
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Connection.Realization
open DifferentialGeometry.Geometry.Operator

noncomputable section

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Spectral

open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert
open DifferentialGeometry.Analysis.Spectral.DeTurck

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
lemma operatorFieldComposition_slotInsert_id_eq (g₀ : SmoothRiemannianMetric I M) (s c : ℕ)
    (Φ : SmoothCcTensor g₀ (s + 1) c) :
    ccOperatorFieldComp (I := I) (M := M) g₀ (s + 1) (s + 1) c Φ
      (slotInsertEndoCc (I := I) (M := M) g₀ s
        (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₀)) = Φ := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  apply ContinuousLinearMap.ext
  intro D
  rw [show ((ccOperatorFieldComp (I := I) (M := M) g₀ (s + 1) (s + 1) c Φ
      (slotInsertEndoCc (I := I) (M := M) g₀ s
        (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₀))).toSection x) D =
      ((show Tensor0SSpace (s + 1) I x →L[ℝ] Tensor0SSpace c I x from Φ.toSection x)
        (slotInsertEndomorphism (I := I) (M := M) (s + 1) 0 x
          (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₀ x) D)) from by
    rw [operatorFieldComposition_toSection]
    rfl]
  refine congrArg _ ?_
  apply Tensor0SSpace.toModel_injective
  refine ContinuousMultilinearMap.ext (fun m => ?_)
  rw [slotInsertEndomorphism_apply_eval]
  rw [show tangentLinearMapToModel
      (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₀ x) (m 0) = m 0 from by
    rw [tangentLinearMapToModel_apply, metricComparisonEndomorphismField_apply,
      metricComparisonEndomorphism_apply, inverseMetricSharpFib_g0FlatCLM,
      ContinuousLinearEquiv.apply_symm_apply]]
  rw [Function.update_eq_self]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
/-- Raising the same covector in two metrics is related by the comparison map. -/
theorem cometricLmodel_eq_metricComparisonEndomorphism (g₀ g₁ : SmoothRiemannianMetric I M)
    (x : M) (α : Tensor0SModel 1 ℝ E) :
    cometricLmodel g₁ x α =
      tangentSpaceModelContinuousLinearEquiv (I := I) x
        (metricComparisonEndomorphism g₀ g₁ x
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (cometricLmodel g₀ x α))) := by
  change inverseMetricSharpFib g₁ x _ =
    metricComparisonEndomorphism g₀ g₁ x (inverseMetricSharpFib g₀ x _)
  rw [metricComparisonEndomorphism_apply, g0FlatCLM_inverseMetricSharpFib]
  rfl

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
omit [BoundarylessManifold I M] [SigmaCompactSpace M] in
/-- Contraction with a second metric factors through the comparison endomorphism. -/
theorem pureTrace_eq_trace_fullRaised (g₀ g₁ : SmoothRiemannianMetric I M)
    (s : ℕ) :
    pureTrace g₀ g₁ s =
      ccOperatorFieldComp (I := I) (M := M) g₀ (s + 2) (s + 2) s
        (pureTrace g₀ g₀ s)
        (slotInsertEndoCc (I := I) (M := M) g₀ (s + 1)
          (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₁)) := by
  classical
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  apply ContinuousLinearMap.ext
  intro Z
  apply Tensor0SSpace.toModel_injective
  apply ContinuousMultilinearMap.ext
  intro mm
  rw [operatorFieldComposition_toSection]
  change Tensor0SSpace.toModel (cometricDoubleTraceFib g₁ s x Z) mm =
    Tensor0SSpace.toModel (cometricDoubleTraceFib g₀ s x
      (slotInsertEndomorphism (s + 2) 0 x (metricComparisonEndomorphismField g₀ g₁ x) Z)) mm
  rw [cometricDoubleTraceFib_toModel, cometricDoubleTraceFib_toModel,
    modelDoubleTrace_apply, modelDoubleTrace_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [slotInsertEndomorphism_apply_eval, tangentLinearMapToModel_apply,
    metricComparisonEndomorphismField_apply, Fin.cons_zero, Fin.update_cons_zero,
    cometricLmodel_eq_metricComparisonEndomorphism g₀ g₁]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
omit [BoundarylessManifold I M] [SigmaCompactSpace M] in
/-- Separate the linear correction to the reference contraction. -/
theorem pureTrace_split (g₀ g₁ : SmoothRiemannianMetric I M) (s : ℕ) :
    pureTrace g₀ g₁ s =
      ccOperatorFieldComp (I := I) (M := M) g₀ (s + 2) (s + 2) s
        (pureTrace g₀ g₀ s)
        (slotInsertEndoCc (I := I) (M := M) g₀ (s + 1)
          (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁)) +
      pureTrace g₀ g₀ s := by
  rw [pureTrace_eq_trace_fullRaised g₀ g₁ s]
  rw [metricComparisonEndomorphismField_eq_diff_add_self g₀ g₁ g₀]
  rw [slotInsertEndoCc_add g₀ (s + 1)]
  rw [DifferentialGeometry.Analysis.Spectral.operatorFieldComposition_add_right (I := I) (M := M) g₀ (s + 2) (s + 2) s
    (pureTrace g₀ g₀ s)]
  rw [operatorFieldComposition_slotInsert_id_eq (I := I) (M := M) g₀ (s + 1) s
    (pureTrace g₀ g₀ s)]

open DifferentialGeometry.TensorMetric
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral

omit [SigmaCompactSpace M] in
/-- The only nonzero pointwise jet of the background trace is its value. -/
theorem riemannianFiberNormSq_iteratedCovGrad_pureTrace_self
    (g : SmoothRiemannianMetric I M) (p i : ℕ) (x : M) :
    riemannianFiberNormSq g (p + 2) (p + i) x
        ((iteratedCovGrad g (p + 2) p i (pureTrace g g p)).toSection x) =
      if i = 0 then (Module.finrank ℝ E : ℝ) ^ (p + 1) else 0 := by
  cases i with
  | zero => exact riemannianFiberNormSq_cometricDoubleTraceFib_self g p x
  | succ i =>
    rw [iteratedCovGrad_eq_zero_of_covGrad_eq_zero g (p + 2) p _
      (pureTrace_self_covGrad_eq_zero g p), SmoothCcTensor.toSection_zero]
    exact riemannianFiberNormSq_zero g _ _ x

/-- The integrated trace jet is constant in its differentiation order. -/
theorem covariantJetNormSq_pureTrace_self (g : SmoothRiemannianMetric I M) (p m : ℕ) :
    covariantJetNormSq g m (pureTrace g g p) =
      (Module.finrank ℝ E : ℝ) ^ (p + 1) * ((riemannianVolumeMeasure I M g) Set.univ).toReal := by
  unfold covariantJetNormSq
  simp_rw [norm_sq_eq_integral_riemannianFiberNormSq, riemannianFiberNormSq_iteratedCovGrad_pureTrace_self]
  simp [MeasureTheory.integral_const, Measure.real, smul_eq_mul, mul_comm]

omit [SigmaCompactSpace M] in
/-- Contraction by a parallel trace costs one dimension factor in the
squared norm at every derivative order, independently of the tensor rank. -/
theorem riemannianFiberNormSq_iteratedCovGrad_trace_comp_le
    (g : SmoothRiemannianMetric I M) {a p : ℕ} (W : SmoothCcTensor g a (p + 2))
    (i : ℕ) (x : M) :
    riemannianFiberNormSq g a (p + i) x
        ((iteratedCovGrad g a p i
          (ccOperatorFieldComp g a (p + 2) p (pureTrace g g p) W)).toSection x) ≤
      (Module.finrank ℝ E : ℝ) * riemannianFiberNormSq g a ((p + 2) + i) x
        ((iteratedCovGrad g a (p + 2) i W).toSection x) := by
  rw [iteratedCovGrad_operatorFieldComposition_parallel_left _ _ _ _ _
    (pureTrace_self_covGrad_eq_zero g p)]
  obtain ⟨n, e, bse, hn, hbse, horth, _, _, _⟩ :=
    exists_tangent_orthonormalBasisRS_with_norm_sum g (p + 2) p x
  refine riemannianFiberNormSq_comp_slotExtendIter_le_of_frame g x e bse hn hbse horth
    a (p + 2) p i (pureTrace g g p) _ _ fun V => ?_
  have h := riemannianFiberNormSq_cometricDoubleTraceFib_eq g g 0 x e bse hn hbse horth
  rw [riemannianFiberNormSq_cometricDoubleTraceFib_self, pow_zero, one_mul, Nat.zero_add,
    pow_one] at h
  rw [h]
  exact sum_sq_cometricDoubleTraceFib_le g g p x e horth V

theorem covariantJetNormSq_trace_comp_le (g : SmoothRiemannianMetric I M) {a p : ℕ}
    (W : SmoothCcTensor g a (p + 2)) (m : ℕ) :
    covariantJetNormSq g m (ccOperatorFieldComp g a (p + 2) p (pureTrace g g p) W) ≤
      (Module.finrank ℝ E : ℝ) * covariantJetNormSq g m W :=
  covariantJetNormSq_le_of_pointwise_iteratedCovGrad_le g _ W
    (riemannianFiberNormSq_iteratedCovGrad_trace_comp_le g W) m

omit [SigmaCompactSpace M] in
/-- At each derivative order, varying the metric in the trace on rank `p + 2`
costs one contraction and `p` identity slots. No lower derivatives are needed. -/
theorem riemannianFiberNormSq_iteratedCovGrad_pureTrace_sub_le
    (g g₁ : SmoothRiemannianMetric I M) (p i : ℕ) (x : M) :
    riemannianFiberNormSq g (p + 2) (p + i) x ((iteratedCovGrad g (p + 2) p i
      (pureTrace g g₁ p - pureTrace g g p)).toSection x) ≤
    (Module.finrank ℝ E : ℝ) ^ (p + 1) * riemannianFiberNormSq g 2 (2 + i) x
      ((iteratedCovGrad g 2 2 i (inverseMetricDifferenceSlotCoefficient g g₁)).toSection x) := by
  rw [pureTrace_split g g₁ p, add_sub_cancel_right, inverseMetricDifferenceSlotCoefficient_eq_slotInsertEndoCc]
  have h := riemannianFiberNormSq_iteratedCovGrad_slotInsertEndoCc_add_le g 1 p
    (metricComparisonDifferenceEndomorphismField g g₁) i x
  rw [Nat.add_comm 1 p] at h
  refine (riemannianFiberNormSq_iteratedCovGrad_trace_comp_le g (p := p) _ i x).trans ?_
  rw [pow_succ', mul_assoc]
  exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)

/-- The same estimate holds in the tensor `L²` norm. -/
theorem norm_sq_iteratedCovGrad_pureTrace_sub_le
    (g g₁ : SmoothRiemannianMetric I M) (p i : ℕ) :
    ‖iteratedCovGrad g (p + 2) p i (pureTrace g g₁ p - pureTrace g g p)‖ ^ 2 ≤
    (Module.finrank ℝ E : ℝ) ^ (p + 1) *
      ‖iteratedCovGrad g 2 2 i (inverseMetricDifferenceSlotCoefficient g g₁)‖ ^ 2 :=
  norm_sq_le_of_riemannianFiberNormSq_le g _ _
    (riemannianFiberNormSq_iteratedCovGrad_pureTrace_sub_le g g₁ p i)

end Spectral
end Analysis
end DifferentialGeometry

end
