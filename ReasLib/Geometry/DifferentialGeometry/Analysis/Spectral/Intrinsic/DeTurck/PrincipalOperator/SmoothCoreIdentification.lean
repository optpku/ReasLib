/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.PrincipalOperator.Bounds
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.PrincipalOperator.PrincipalCometric
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.TensorHilbert.MetricPerturbation.InverseDifference

/-! # Smooth metrics on the spectral Sobolev scale

Changing the metric in one tensor slot is transitive. Reversing the metrics
gives a two-sided inverse in every Sobolev order. This identifies the
rough perturbation formula on smooth, positive metrics without a smallness
hypothesis.
-/

noncomputable section

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Connection
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Spectral.DeTurck
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

variable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

/-- Compare two smooth metrics in the first slot, with Sobolev norms
taken relative to a third metric. -/
def metricComparisonSlotOperator (g a b : SmoothRiemannianMetric I M) (s m : ℕ) :
    TensorHsEnd g (s + 1) m :=
  appHs g (s + 1) (s + 1) m (slotInsertEndoCc g s (metricComparisonEndomorphismField a b))

theorem metricComparisonSlotOperator_self (g a : SmoothRiemannianMetric I M) (s m : ℕ) :
    metricComparisonSlotOperator g a a s m = 1 := by
  let F := metricComparisonSlotOperator g a a s m
  apply ContinuousLinearMap.ext
  intro U
  refine (ccTensorToHs_denseRange g (s + 1) m).induction_on U
    (isClosed_eq F.continuous continuous_id) ?_
  intro W
  rw [metricComparisonSlotOperator, appHs_apply_ccTensorToHs]
  change ccTensorToHs g (s + 1) m _ = ccTensorToHs g (s + 1) m W
  congr 1
  apply smoothCcTensor_ext_of_unitModel g
  intro x
  simp only [unitModel, operatorFieldApplication_toSection, slotInsertEndoCc_toSection,
    metricComparisonEndomorphismField_apply, metricComparisonEndomorphism_self,
    slotInsertFib_id, ContinuousLinearMap.id_comp]

theorem metricComparisonSlotOperator_mul
    (g a b c : SmoothRiemannianMetric I M) (s m : ℕ) :
    metricComparisonSlotOperator g a b s m * metricComparisonSlotOperator g b c s m =
      metricComparisonSlotOperator g a c s m := by
  apply ContinuousLinearMap.ext
  intro U
  refine (ccTensorToHs_denseRange g (s + 1) m).induction_on U
    (isClosed_eq ((metricComparisonSlotOperator g a b s m).continuous.comp
      (metricComparisonSlotOperator g b c s m).continuous)
      (metricComparisonSlotOperator g a c s m).continuous) ?_
  intro W
  change metricComparisonSlotOperator g a b s m
    (metricComparisonSlotOperator g b c s m (ccTensorToHs g (s + 1) m W)) = _
  simp only [metricComparisonSlotOperator, appHs_apply_ccTensorToHs]
  congr 1
  apply smoothCcTensor_ext_of_unitModel g
  intro x
  simp only [unitModel, operatorFieldApplication_toSection, slotInsertEndoCc_toSection,
    metricComparisonEndomorphismField_apply, ← ContinuousLinearMap.comp_assoc,
    slotInsertFib_comp, metricComparisonEndomorphism_comp]

theorem metricComparisonSlotOperator_inverse (g a b : SmoothRiemannianMetric I M) (s m : ℕ) :
    Ring.inverse (metricComparisonSlotOperator g a b s m) =
      metricComparisonSlotOperator g b a s m := by
  let u : (TensorHsEnd g (s + 1) m)ˣ :=
    ⟨metricComparisonSlotOperator g a b s m, metricComparisonSlotOperator g b a s m,
      by rw [metricComparisonSlotOperator_mul, metricComparisonSlotOperator_self],
      by rw [metricComparisonSlotOperator_mul, metricComparisonSlotOperator_self]⟩
  exact Ring.inverse_unit u

theorem metricComparisonSlotOperator_eq_one_add
    (g a b : SmoothRiemannianMetric I M) (s m : ℕ) :
    metricComparisonSlotOperator g a b s m =
      1 + appHs g (s + 1) (s + 1) m
        (slotInsertEndoCc g s (metricComparisonDifferenceEndomorphismField a b)) := by
  rw [metricComparisonSlotOperator, metricComparisonEndomorphismField_eq_diff_add_self a b g,
    slotInsertEndoCc_add, add_comm (1 : TensorHsEnd g (s + 1) m),
    ← metricComparisonSlotOperator_self g g s m]
  apply ContinuousLinearMap.ext
  intro U
  exact appHs_add g (s + 1) (s + 1) m _ _ U

theorem inverseMetricPerturbationCorrection_apply_smoothCore
    (hDim : Module.finrank ℝ E = 3) (g₀ g₁ : SmoothRiemannianMetric I M)
    (s m : ℕ) (hm : m ≤ 2) (T : SmoothCcTensor g₀ 0 2)
    (htie : ∀ (y : M) (v w : TangentSpace I y),
      g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm g₀ T y v w) :
    inverseMetricPerturbationCorrection g₀ s m (ccTensorToHs g₀ 2 2 T) =
      appHs g₀ (s + 1) (s + 1) m
        (slotInsertEndoCc g₀ s (metricComparisonDifferenceEndomorphismField g₀ g₁)) := by
  rw [inverseMetricPerturbationCorrection, metricPerturbationOperator_apply_smoothCore
    hDim g₀ s m hm T]
  change Ring.inverse (1 + appHs g₀ (s + 1) (s + 1) m
    (slotInsertEndoCc g₀ s (symmRaiseEndo g₀ T))) - 1 = _
  rw [symmRaiseEndo_eq_metricComparisonDifference g₀ g₁ T htie,
    ← metricComparisonSlotOperator_eq_one_add, metricComparisonSlotOperator_inverse,
    metricComparisonSlotOperator_eq_one_add, add_sub_cancel_left]

theorem lowRegularityPrincipalOperator_apply_smoothCore
    (hDim : Module.finrank ℝ E = 3) (g₀ g₁ : SmoothRiemannianMetric I M)
    (m : ℕ) (hm : m ≤ 2) (T : SmoothCcTensor g₀ 0 2)
    (htie : ∀ (y : M) (v w : TangentSpace I y),
      g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm g₀ T y v w) :
    lowRegularityPrincipalOperator g₀ 2 m (ccTensorToHs g₀ 2 2 T) =
      principalCometricOperator g₀ g₁ m := by
  apply ContinuousLinearMap.ext
  intro U
  refine (ccTensorToHs_denseRange g₀ 2 ((m + 2 : ℕ) : ℝ)).induction_on U
    (isClosed_eq (lowRegularityPrincipalOperator g₀ 2 m _).continuous
      (principalCometricOperator g₀ g₁ m).continuous) ?_
  intro W
  rw [lowRegularityPrincipalOperator, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, iterCovGradHs_apply_ccTensorToHs,
    inverseMetricPerturbationCorrection_apply_smoothCore hDim g₀ g₁ 3 m hm T htie,
    appHs_apply_ccTensorToHs, appHs_apply_ccTensorToHs,
    principalCometricOperator_apply_smoothCore, deTurckPrincipalCometricTerm,
    deTurckPrincipalCometricCoeff_eq_operatorFieldComposition_doubleTrace_slotInsertEndo]
  apply congrArg (ccTensorToHs g₀ 2 (m : ℝ))
  exact operatorFieldApplication_assoc g₀ 4 4 2 _ _ _

/-- The inverse-metric correction is locally Lipschitz on the smooth
metric locus, in operator norm on each Sobolev space through order two. -/
theorem inverseMetricDifferenceSlotOperator_lipschitz
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) (s m : ℕ) (hm : m ≤ 2) :
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 ≤ C ∧
      ∀ (T U : SmoothCcTensor g 0 2)
        (gT gU : SmoothRiemannianMetric I M),
        (∀ (y : M) (v w : TangentSpace I y),
          gT.inner y v w =
            g.inner y v w +
              ccTensorBilinSymm g T y v w) →
        (∀ (y : M) (v w : TangentSpace I y),
          gU.inner y v w =
            g.inner y v w +
              ccTensorBilinSymm g U y v w) →
        ‖ccTensorToHs g 2 (2 : ℝ) T‖ ≤ ρ →
        ‖ccTensorToHs g 2 (2 : ℝ) U‖ ≤ ρ →
        ‖appHs g (s + 1) (s + 1) m
              (slotInsertEndoCc g s (metricComparisonDifferenceEndomorphismField g gT)) -
            appHs g (s + 1) (s + 1) m
              (slotInsertEndoCc g s (metricComparisonDifferenceEndomorphismField g gU))‖ ≤
          C * ‖ccTensorToHs g 2 2 T - ccTensorToHs g 2 2 U‖ := by
  obtain ⟨ρ, C, hρ, hC, _, hLip⟩ := exists_inverseMetricPerturbationCorrection_bounds g s m
  refine ⟨ρ, 2 * C, hρ, by positivity, ?_⟩
  intro T U gT gU ht hu hT hU
  rw [← inverseMetricPerturbationCorrection_apply_smoothCore hDim g gT s m hm T ht,
    ← inverseMetricPerturbationCorrection_apply_smoothCore hDim g gU s m hm U hu]
  exact hLip _ _ hT hU

/-- Smooth principal operators have the same local Lipschitz estimate as
the extension to rough metric perturbations. -/
theorem principalCometricOperator_lipschitz
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) (m : ℕ) (hm : m ≤ 2) :
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 ≤ C ∧
      ∀ (T U : SmoothCcTensor g 0 2)
        (gT gU : SmoothRiemannianMetric I M),
        (∀ (y : M) (v w : TangentSpace I y),
          gT.inner y v w =
            g.inner y v w +
              ccTensorBilinSymm g T y v w) →
        (∀ (y : M) (v w : TangentSpace I y),
          gU.inner y v w =
            g.inner y v w +
              ccTensorBilinSymm g U y v w) →
        ‖ccTensorToHs g 2 (2 : ℝ) T‖ ≤ ρ →
        ‖ccTensorToHs g 2 (2 : ℝ) U‖ ≤ ρ →
        ‖principalCometricOperator g gT m - principalCometricOperator g gU m‖ ≤
          C * ‖ccTensorToHs g 2 2 T - ccTensorToHs g 2 2 U‖ := by
  obtain ⟨ρ, C, hρ, _, hLip⟩ := lowRegularityPrincipalOperator_bounds g 2 m
  refine ⟨ρ, C, hρ, C.coe_nonneg, ?_⟩
  intro T U gT gU ht hu hT hU
  rw [← lowRegularityPrincipalOperator_apply_smoothCore hDim g gT m hm T ht,
    ← lowRegularityPrincipalOperator_apply_smoothCore hDim g gU m hm U hu]
  simpa only [dist_eq_norm] using
    hLip.dist_le_mul (ccTensorToHs g 2 2 T) hT (ccTensorToHs g 2 2 U) hU

end DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

end
