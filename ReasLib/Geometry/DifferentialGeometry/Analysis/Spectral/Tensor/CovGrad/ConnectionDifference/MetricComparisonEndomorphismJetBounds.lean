/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.ConnectionDifference.JetTower
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.TensorHilbert.MetricPerturbation.CovariantOrderCoefficient.ReindexingNorm
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.ConnectionDifference.RecoveryEndomorphismJetBounds
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.OperatorField.Algebra.IteratedApplication
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.ConnectionDifference.RaisedKoszul.CometricRaise
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.AntidiagonalTupleProductGrid

open DifferentialGeometry.TensorMetric (riemannianFiberNormSq_eq_sum_component_sq_of_basis)

open DifferentialGeometry.SmoothRiemannianMetric (metric_inner_cauchy_schwarz_sq)
open DifferentialGeometry.TensorMetric
  (coframeS coframeS_apply exists_tangent_orthonormalBasisRS_with_norm_sum fiberNormSqComponent
   riemannianFiberNormSq riemannianFiberNormSq_add_le riemannianFiberNormSq_nonneg
   riemannianFiberNormSq_sum_le_card_mul)
open DifferentialGeometry.Geometry.Connection.Realization
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

noncomputable section

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Spectral

open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Analysis.Sobolev
    DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert
open DifferentialGeometry.TensorRSNabla
open DifferentialGeometry.Analysis.Spectral.MetricRealization
  (metricCauchySchwarzBound ccTensorBilinSymm ccTensorBilinSymm_symm)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

def metricComparisonEndomorphismField (g₀ g₁ : SmoothRiemannianMetric I M) :
    ContMDiffSection I (E →L[ℝ] E) ∞
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x) where
  toFun := fun x : M => metricComparisonEndomorphism (I := I) g₀ g₁ x
  contMDiff_toFun := by
    apply contMDiff_clm_section_of_pointwise (I := I) (M := M)
      (F₁ := E) (V₁ := fun z : M => TangentSpace I z)
      (F₂ := E) (V₂ := fun z : M => TangentSpace I z)
      (φ := fun x => metricComparisonEndomorphism (I := I) g₀ g₁ x)
    intro Y
    have hsharpY : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
        (fun b : M => TotalSpace.mk' E (E := fun z : M => TangentSpace I z) b
          (DifferentialGeometry.Geometry.Operator.metricSharp
            (I := I) g₁ b (g₀.inner b (Y b)).toLinearMap)) := by
      apply metricSharp_contMDiff_total (I := I) g₁
      intro γ j
      exact metricFlat_chartComponent_contMDiffOn (I := I) g₀ Y γ j
    refine hsharpY.congr (fun x => ?_)
    rw [metricComparisonEndomorphism_apply, inverseMetricSharpFib_g0FlatCLM_eq_metricSharp]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M]
    [SigmaCompactSpace M] in
omit [I.Boundaryless] in
@[simp] lemma metricComparisonEndomorphismField_apply (g₀ g₁ : SmoothRiemannianMetric I M) (x : M) :
    (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₁ x) =
      metricComparisonEndomorphism (I := I) g₀ g₁ x := rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M]
    [I.Boundaryless] [SigmaCompactSpace M] in
/-- Split the comparison field into its variation and the identity field.
The identity can be expressed using any reference metric. -/
theorem metricComparisonEndomorphismField_eq_diff_add_self
    (g₀ g₁ g : SmoothRiemannianMetric I M) :
    metricComparisonEndomorphismField g₀ g₁ =
      metricComparisonDifferenceEndomorphismField g₀ g₁ +
        metricComparisonEndomorphismField g g := by
  apply ContMDiffSection.ext
  intro x
  rw [ContMDiffSection.coe_add]
  change metricComparisonEndomorphism g₀ g₁ x =
    metricComparisonDifferenceEndomorphism g₀ g₁ x + metricComparisonEndomorphism g g x
  rw [metricComparisonEndomorphism_self, metricComparisonDifferenceEndomorphism,
    sub_add_cancel]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma slotExtendFib_comp (p q r : ℕ) (x : M)
    (A : Tensor0SSpace p I x →L[ℝ] Tensor0SSpace q I x)
    (B : Tensor0SSpace r I x →L[ℝ] Tensor0SSpace p I x) :
    (slotExtendPointwise (I := I) (M := M) p q x A).comp
        (slotExtendPointwise (I := I) (M := M) r p x B) =
      slotExtendPointwise (I := I) (M := M) r q x (A.comp B) := by
  apply ContinuousLinearMap.ext
  intro D
  rw [ContinuousLinearMap.comp_apply]
  rw [slotExtendFib_apply, slotExtendFib_apply, slotExtendFib_apply]
  rw [ContinuousLinearEquiv.apply_symm_apply]
  rw [ContinuousLinearMap.comp_assoc]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma slotExtendFib_id_eq (r : ℕ) (x : M) :
    slotExtendPointwise (I := I) (M := M) r r x
        (ContinuousLinearMap.id ℝ (Tensor0SSpace r I x)) =
      ContinuousLinearMap.id ℝ (Tensor0SSpace (r + 1) I x) := by
  apply ContinuousLinearMap.ext
  intro D
  rw [slotExtendFib_apply, ContinuousLinearMap.id_comp,
    ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearMap.id_apply]

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private lemma operatorFieldComposition_recovery_eq (g₀ g₁ : SmoothRiemannianMetric I M) :
    ccOperatorFieldComp (I := I) (M := M) g₀ 1 1 1
        (slotInsertEndoCc (I := I) (M := M) g₀ 0 (metricComparisonEndomorphismField (I := I) (M := M) g₁ g₀))
        (slotInsertEndoCc (I := I) (M := M) g₀ 0 (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₁))
          =
      slotInsertEndoCc (I := I) (M := M) g₀ 0
        (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₀) := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  rw [operatorFieldComposition_toSection]
  simp only [slotInsertEndoCc_toSection, metricComparisonEndomorphismField_apply]
  rw [slotInsertFib_comp, metricComparisonEndomorphism_comp,
    metricComparisonEndomorphism_self, metricComparisonEndomorphism_self]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M]
    [I.Boundaryless] [SigmaCompactSpace M] in
lemma endoCovariantDerivative_fullRaised_self_eq_zero (g₀ : SmoothRiemannianMetric I M)
    (Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) (v : TangentSpace I x) :
    ((endoCovariantDerivative (I := I) (M := M) g₀)
        (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₀) x v) (Y x) = 0 := by
  have hLeib := endoCovariantDerivative_apply (I := I) (M := M) g₀
    (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₀) Y x v
  have hΛapp : (fun y : M => (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₀ y) (Y y)) =
      (fun y : M => Y y) := by
    funext y
    rw [metricComparisonEndomorphismField_apply, metricComparisonEndomorphism_self, ContinuousLinearMap.id_apply]
  rw [hLeib, hΛapp]
  rw [metricComparisonEndomorphismField_apply, metricComparisonEndomorphism_self, ContinuousLinearMap.id_apply]
  rw [sub_self]

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
lemma covGrad_slotInsert_self_eq_zero (g₀ : SmoothRiemannianMetric I M) :
    covGrad (I := I) (M := M) g₀ 1 1
        (slotInsertEndoCc (I := I) (M := M) g₀ 0
          (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₀)) = 0 := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  apply ContinuousLinearMap.ext
  intro D
  apply Tensor0SSpace.toModel_injective
  refine ContinuousMultilinearMap.ext (fun m => ?_)
  rw [covGrad_toSection_apply_eval (I := I) (M := M) g₀ 1 1
    (slotInsertEndoCc (I := I) (M := M) g₀ 0
      (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₀)) x D m]
  rw [tensorCovDerivAt_slotInsertEndoCc_eq (I := I) (M := M) g₀ 0
    (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₀) x (m 0)]
  rw [show ((endoCovariantDerivative (I := I) (M := M) g₀)
        (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₀) x
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 0))) =
      (0 : TangentSpace I x →L[ℝ] TangentSpace I x) from by
    apply ContinuousLinearMap.ext
    intro w
    rw [zero_apply]
    obtain ⟨Y, hY⟩ := ContMDiffSection.exists_eq_at (I := I)
      (F := E) (V := fun y : M => TangentSpace I y) (n := (⊤ : ℕ∞)) x w
    rw [← hY]
    exact endoCovariantDerivative_fullRaised_self_eq_zero (I := I) (M := M) g₀ Y x
      ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 0))]
  rw [show slotInsertEndomorphism (I := I) (M := M) (0 + 1) 0 x
        (0 : TangentSpace I x →L[ℝ] TangentSpace I x) = 0 from by
    rw [show (0 : TangentSpace I x →L[ℝ] TangentSpace I x) =
        (0 : ℝ) • (0 : TangentSpace I x →L[ℝ] TangentSpace I x) from (zero_smul ℝ _).symm,
      slotInsertEndomorphism_smul_left, zero_smul]]
  simp [SmoothCcTensor.toSection_zero]

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
lemma iteratedCovGrad_slotInsert_self_eq_zero (g₀ : SmoothRiemannianMetric I M) (m : ℕ) :
    iteratedCovGrad (I := I) g₀ 1 1 (m + 1)
        (slotInsertEndoCc (I := I) (M := M) g₀ 0
          (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₀)) = 0 :=
  iteratedCovGrad_eq_zero_of_covGrad_eq_zero (I := I) (M := M) g₀ 1 1
    (slotInsertEndoCc (I := I) (M := M) g₀ 0 (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₀))
    (covGrad_slotInsert_self_eq_zero (I := I) (M := M) g₀) m

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private lemma slotInsertEndoCc_raisedEndoField_comp_swap_eq_id (g₀ g₁ : SmoothRiemannianMetric I M)
    (x : M) :
    (show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 1 I x from
        (slotInsertEndoCc (I := I) (M := M) g₀ 0
          (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₁)).toSection x).comp
      (show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 1 I x from
        (slotInsertEndoCc (I := I) (M := M) g₀ 0
          (metricComparisonEndomorphismField (I := I) (M := M) g₁ g₀)).toSection x) =
      ContinuousLinearMap.id ℝ (Tensor0SSpace 1 I x) := by
  simp only [slotInsertEndoCc_toSection, metricComparisonEndomorphismField_apply]
  rw [slotInsertFib_comp, metricComparisonEndomorphism_comp,
    metricComparisonEndomorphism_self, slotInsertFib_id]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
    [BoundarylessManifold I M] [SigmaCompactSpace M] in
private lemma slotInsertIter_recovery_comp_eq_id (g₀ g₁ : SmoothRiemannianMetric I M)
    (w : ℕ) (x : M) :
    (show Tensor0SSpace (1 + w) I x →L[ℝ] Tensor0SSpace (1 + w) I x from
        (slotExtendIter (I := I) (M := M) g₀ 1 1 w
          (slotInsertEndoCc (I := I) (M := M) g₀ 0
            (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₁))).toSection x).comp
      (show Tensor0SSpace (1 + w) I x →L[ℝ] Tensor0SSpace (1 + w) I x from
        (slotExtendIter (I := I) (M := M) g₀ 1 1 w
          (slotInsertEndoCc (I := I) (M := M) g₀ 0
            (metricComparisonEndomorphismField (I := I) (M := M) g₁ g₀))).toSection x) =
      ContinuousLinearMap.id ℝ (Tensor0SSpace (1 + w) I x) := by
  induction w with
  | zero =>
      exact slotInsertEndoCc_raisedEndoField_comp_swap_eq_id (I := I) (M := M) g₀ g₁ x
  | succ w ih =>
      rw [show slotExtendIter (I := I) (M := M) g₀ 1 1 (w + 1)
            (slotInsertEndoCc (I := I) (M := M) g₀ 0
              (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₁)) =
          slotExtend (I := I) (M := M) g₀ (1 + w) (1 + w)
            (slotExtendIter (I := I) (M := M) g₀ 1 1 w
              (slotInsertEndoCc (I := I) (M := M) g₀ 0
                (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₁))) from rfl]
      rw [show slotExtendIter (I := I) (M := M) g₀ 1 1 (w + 1)
            (slotInsertEndoCc (I := I) (M := M) g₀ 0
              (metricComparisonEndomorphismField (I := I) (M := M) g₁ g₀)) =
          slotExtend (I := I) (M := M) g₀ (1 + w) (1 + w)
            (slotExtendIter (I := I) (M := M) g₀ 1 1 w
              (slotInsertEndoCc (I := I) (M := M) g₀ 0
                (metricComparisonEndomorphismField (I := I) (M := M) g₁ g₀))) from rfl]
      rw [slotExtend_toSection, slotExtend_toSection, slotExtendFib_comp, ih]
      exact slotExtendFib_id_eq (I := I) (M := M) (1 + w) x

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
    [BoundarylessManifold I M] [SigmaCompactSpace M] in
private lemma master_isolation' (g₀ g₁ : SmoothRiemannianMetric I M) (w : ℕ)
    (X : SmoothCcTensor g₀ 1 (1 + w)) :
    ccOperatorFieldComp (I := I) (M := M) g₀ 1 (1 + w) (1 + w)
        (slotExtendIter (I := I) (M := M) g₀ 1 1 w
          (slotInsertEndoCc (I := I) (M := M) g₀ 0
            (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₁)))
        (ccOperatorFieldComp (I := I) (M := M) g₀ 1 (1 + w) (1 + w)
          (slotExtendIter (I := I) (M := M) g₀ 1 1 w
            (slotInsertEndoCc (I := I) (M := M) g₀ 0
              (metricComparisonEndomorphismField (I := I) (M := M) g₁ g₀))) X) = X := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  rw [operatorFieldComposition_toSection, operatorFieldComposition_toSection]
  rw [← ContinuousLinearMap.comp_assoc]
  rw [slotInsertIter_recovery_comp_eq_id (I := I) (M := M) g₀ g₁ w x]
  rw [ContinuousLinearMap.id_comp]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
omit [FiniteDimensional ℝ E] in
private lemma cotangentToDual_slotInsertEndoFib (x : M)
    (Λ : TangentSpace I x →L[ℝ] TangentSpace I x) (om : Tensor0SSpace 1 I x)
    (w : TangentSpace I x) :
    cotangentToDual (I := I)
        (slotInsertEndomorphism (I := I) (M := M) 1 0 x Λ om) w =
      cotangentToDual (I := I) om (Λ w) := by
  rw [cotangentToDual_apply, cotangentToDual_apply]
  change Tensor0SSpace.eval (slotInsertEndomorphism (I := I) (M := M) 1 0 x Λ om)
      (fun _ : Fin 1 => w) = Tensor0SSpace.eval om (fun _ : Fin 1 => Λ w)
  rw [slotInsertEndomorphism_apply_natural]
  congr 1
  funext k
  fin_cases k
  simp

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
/-- On covectors, lowering after raising is precomposition by the
metric comparison on tangent vectors. -/
theorem sharpFlatEndoCc_eq_slotInsert (g₀ g₁ : SmoothRiemannianMetric I M) :
    sharpFlatEndoCc g₀ g₁ =
      slotInsertEndoCc g₀ 0 (metricComparisonEndomorphismField g₀ g₁) := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  apply tensorRSSpace_ext 1 1 x
  intro om
  apply cotangentToDualLinear_injective (I := I) (x := x)
  apply LinearMap.ext
  intro w
  rw [cotangentToDualLinear_apply, cotangentToDualLinear_apply]
  change cotangentToDual (g0FlatCLM g₀ x (inverseMetricSharpFib g₁ x om)) w =
    cotangentToDual (slotInsertEndomorphism 1 0 x (metricComparisonEndomorphism g₀ g₁ x) om) w
  rw [cotangentToDual_g0FlatCLM, cotangentToDual_slotInsertEndoFib, inner_sharp_mixed]

omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
private lemma slotInsertEndoCc_gInvDiffRaised_eq_cometricRaise
    (g₀ g₁ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2)
    (htie : ∀ (y : M) (v w : TangentSpace I y),
      g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ T y v w) :
    slotInsertEndoCc (I := I) (M := M) g₀ 0 (metricComparisonDifferenceEndomorphismField (I := I) g₁ g₀) =
      cometricRaiseSlot0Field (I := I) (M := M) g₀ 0 (ccTensor02Symm (I := I) (M := M) g₀ T) := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  apply tensorRSSpace_ext 1 1 x
  intro om
  apply cotangentToDualLinear_injective (I := I) (x := x)
  apply LinearMap.ext
  intro w
  rw [cotangentToDualLinear_apply, cotangentToDualLinear_apply]
  rw [cotangentToDual_cometricRaiseSlot0_eq (I := I) (M := M) g₀ T x om w]
  simp only [slotInsertEndoCc_toSection]
  rw [show (metricComparisonDifferenceEndomorphismField (I := I) g₁ g₀ x) =
      metricComparisonDifferenceEndomorphism (I := I) g₁ g₀ x from rfl]
  rw [cotangentToDual_slotInsertEndoFib (I := I) (M := M) x
    (metricComparisonDifferenceEndomorphism (I := I) g₁ g₀ x) om w]
  rw [← cotangentToDualLinear_apply, ← inverseMetricSharpFib_inner]
  rw [g₀.symm x (inverseMetricSharpFib (I := I) g₀ x om)
    (metricComparisonDifferenceEndomorphism (I := I) g₁ g₀ x w)]
  rw [inner_g1_metricComparisonDifferenceEndomorphism (I := I) g₁ g₀ x w
    (inverseMetricSharpFib (I := I) g₀ x om)]
  rw [htie x w (inverseMetricSharpFib (I := I) g₀ x om)]
  rw [add_sub_cancel_left]
  rw [ccTensorBilinSymm_symm (I := I) g₀ T x w (inverseMetricSharpFib (I := I) g₀ x om)]

omit [NeZero (Module.finrank ℝ E)] in
omit [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private lemma slotInsert_recovery_decomp
    (g₀ g₁ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2)
    (htie : ∀ (y : M) (v w : TangentSpace I y),
      g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ T y v w) :
    slotInsertEndoCc (I := I) (M := M) g₀ 0 (metricComparisonEndomorphismField (I := I) (M := M) g₁ g₀) =
      slotInsertEndoCc (I := I) (M := M) g₀ 0
          (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₀) +
        cometricRaiseSlot0Field (I := I) (M := M) g₀ 0 (ccTensor02Symm (I := I) (M := M) g₀ T) := by
  rw [metricComparisonEndomorphismField_eq_diff_add_self g₁ g₀ g₀]
  rw [slotInsertEndoCc_add]
  rw [slotInsertEndoCc_gInvDiffRaised_eq_cometricRaise (I := I) (M := M) g₀ g₁ T htie]
  exact add_comm _ _

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
private lemma riemannianFiberNormSq_iteratedCovGrad_SI_M_succ_le
    (g₀ g₁ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2)
    (htie : ∀ (y : M) (v w : TangentSpace I y),
      g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ T y v w)
    (j : ℕ) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + (j + 1)) x
        ((iteratedCovGrad (I := I) g₀ 1 1 (j + 1)
          (slotInsertEndoCc (I := I) (M := M) g₀ 0
            (metricComparisonEndomorphismField (I := I) (M := M) g₁ g₀))).toSection x) ≤
      riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (j + 1)) x
        ((iteratedCovGrad (I := I) g₀ 0 2 (j + 1) T).toSection x) := by
  rw [slotInsert_recovery_decomp (I := I) (M := M) g₀ g₁ T htie, iteratedCovGrad_add]
  rw [show ((iteratedCovGrad (I := I) g₀ 1 1 (j + 1)
        (slotInsertEndoCc (I := I) (M := M) g₀ 0
          (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₀)) +
        iteratedCovGrad (I := I) g₀ 1 1 (j + 1)
          (cometricRaiseSlot0Field (I := I) (M := M) g₀ 0
            (ccTensor02Symm (I := I) (M := M) g₀ T))).toSection x) =
      (iteratedCovGrad (I := I) g₀ 1 1 (j + 1)
        (slotInsertEndoCc (I := I) (M := M) g₀ 0
          (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₀))).toSection x +
        (iteratedCovGrad (I := I) g₀ 1 1 (j + 1)
          (cometricRaiseSlot0Field (I := I) (M := M) g₀ 0
            (ccTensor02Symm (I := I) (M := M) g₀ T))).toSection x from by
    rw [SmoothCcTensor.toSection_add]; rfl]
  rw [iteratedCovGrad_slotInsert_self_eq_zero (I := I) (M := M) g₀ j]
  rw [show ((0 : SmoothCcTensor g₀ 1 (1 + (j + 1))).toSection x) =
      (0 : TensorRSSpace 1 (1 + (j + 1)) I x) from by rw [SmoothCcTensor.toSection_zero]; rfl]
  rw [zero_add]
  refine le_trans (le_of_eq ?_)
    (riemannianFiberNormSq_iteratedCovGrad_tensorSymmetrization_le (I := I) (M := M) g₀ T (j + 1) x)
  exact riemannianFiberNormSq_iteratedCovGrad_cometricRaiseSlot0Field_eq (E := E) (I := I) (M := M)
    g₀ 0
    (ccTensor02Symm (I := I) (M := M) g₀ T) (j + 1) x

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
private lemma riemannianFiberNormSq_operatorFieldApplicationLeibnizPsi_recovery_le
    (g₀ g₁ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2)
    (htie : ∀ (y : M) (v w : TangentSpace I y),
      g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ T y v w)
    (m : ℕ) (k : ℕ) (hk : k ≤ m) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g₀ (1 + k) (1 + (m + 1)) x
        ((operatorFieldApplicationLeibnizPsi (I := I) (M := M) g₀ 1 1
          (slotInsertEndoCc (I := I) (M := M) g₀ 0
            (metricComparisonEndomorphismField (I := I) (M := M) g₁ g₀)) (m + 1) k).toSection x) ≤
      4 ^ (m + 1) * (Module.finrank ℝ E : ℝ) ^ k *
        riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + ((m - k) + 1)) x
          ((iteratedCovGrad (I := I) g₀ 0 2 ((m - k) + 1) T).toSection x) := by
  let Φ := slotInsertEndoCc g₀ 0 (metricComparisonEndomorphismField g₁ g₀)
  have hkey := riemannianFiberNormSq_iteratedCovGrad_operatorFieldApplicationLeibnizPsi_binomial_le
    g₀ 1 1 Φ (m + 1) k 0 (by omega) x
  refine hkey.trans (mul_le_mul ?_ ?_ (riemannianFiberNormSq_nonneg g₀ _ _ x _) (by positivity))
  · refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have hchoose : ((m + 1).choose k : ℝ) ≤ 2 ^ (m + 1) := by
      exact_mod_cast Nat.choose_le_two_pow (m + 1) k
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hchoose 2).trans_eq ?_
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    norm_num
  · rw [riemannianFiberNormSq_iteratedCovGrad_order_congr g₀ 1 1
      (show (m + 1) - k + 0 = (m - k) + 1 by omega) Φ x]
    exact riemannianFiberNormSq_iteratedCovGrad_SI_M_succ_le g₀ g₁ T htie (m - k) x

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
private lemma riemannianFiberNormSq_iteratedCovGrad_SI_F_leibniz_grid_bound
    (g₀ g₁ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2)
    (htie : ∀ (y : M) (v w : TangentSpace I y),
      g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ T y v w)
    (m : ℕ) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + (m + 1)) x
        ((iteratedCovGrad (I := I) g₀ 1 1 (m + 1)
          (slotInsertEndoCc (I := I) (M := M) g₀ 0
            (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₁))).toSection x) ≤
      (Module.finrank ℝ E : ℝ) ^ (m + 1) *
        riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + 0) x
          ((iteratedCovGrad (I := I) g₀ 1 1 0
            (slotInsertEndoCc (I := I) (M := M) g₀ 0
              (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₁))).toSection x) *
        ((m + 1 : ℝ) * ∑ k ∈ Finset.range (m + 1),
          (4 ^ (m + 1) * (Module.finrank ℝ E : ℝ) ^ k *
            riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + ((m - k) + 1)) x
              ((iteratedCovGrad (I := I) g₀ 0 2 ((m - k) + 1) T).toSection x)) *
            riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + k) x
              ((iteratedCovGrad (I := I) g₀ 1 1 k
                (slotInsertEndoCc (I := I) (M := M) g₀ 0
                  (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₁))).toSection x)) := by
  have hleib := iteratedCovGrad_operatorFieldComposition_eq (I := I) (M := M) g₀ 1 1 1
    (slotInsertEndoCc (I := I) (M := M) g₀ 0 (metricComparisonEndomorphismField (I := I) (M := M) g₁ g₀))
    (slotInsertEndoCc (I := I) (M := M) g₀ 0 (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₁))
      (m + 1)
  rw [operatorFieldComposition_recovery_eq (I := I) (M := M) g₀ g₁,
    iteratedCovGrad_slotInsert_self_eq_zero (I := I) (M := M) g₀ m,
    Finset.sum_range_succ,
    operatorFieldApplicationLeibnizPsi_diag (I := I) (M := M) g₀ 1 1
      (slotInsertEndoCc (I := I) (M := M) g₀ 0 (metricComparisonEndomorphismField (I := I) (M := M) g₁ g₀))
      (m + 1)] at hleib
  set sigSum := ∑ k ∈ Finset.range (m + 1), ccOperatorFieldComp (I := I) (M := M) g₀ 1 (1 + k)
    (1 + (m + 1))
    (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g₀ 1 1
      (slotInsertEndoCc (I := I) (M := M) g₀ 0 (metricComparisonEndomorphismField (I := I) (M := M) g₁ g₀))
      (m + 1) k)
    (iteratedCovGrad (I := I) g₀ 1 1 k
      (slotInsertEndoCc (I := I) (M := M) g₀ 0 (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₁)))
    with hsigDef
  have hdiag : ccOperatorFieldComp (I := I) (M := M) g₀ 1 (1 + (m + 1)) (1 + (m + 1))
        (slotExtendIter (I := I) (M := M) g₀ 1 1 (m + 1)
          (slotInsertEndoCc (I := I) (M := M) g₀ 0
            (metricComparisonEndomorphismField (I := I) (M := M) g₁ g₀)))
        (iteratedCovGrad (I := I) g₀ 1 1 (m + 1)
          (slotInsertEndoCc (I := I) (M := M) g₀ 0
            (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₁))) = -sigSum :=
    eq_neg_of_add_eq_zero_right hleib.symm
  have hmi := master_isolation' (I := I) (M := M) g₀ g₁ (m + 1)
    (iteratedCovGrad (I := I) g₀ 1 1 (m + 1)
      (slotInsertEndoCc (I := I) (M := M) g₀ 0 (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₁)))
  rw [hdiag] at hmi
  have hsigToSection : (sigSum.toSection x : TensorRSSpace 1 (1 + (m + 1)) I x) =
      ∑ k ∈ Finset.range (m + 1),
        ((ccOperatorFieldComp (I := I) (M := M) g₀ 1 (1 + k) (1 + (m + 1))
          (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g₀ 1 1
            (slotInsertEndoCc (I := I) (M := M) g₀ 0
              (metricComparisonEndomorphismField (I := I) (M := M) g₁ g₀)) (m + 1) k)
          (iteratedCovGrad (I := I) g₀ 1 1 k
            (slotInsertEndoCc (I := I) (M := M) g₀ 0
              (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₁)))).toSection x) := by
    rw [hsigDef, SmoothCcTensor.toSection_sum_apply]
  have hSigmaBound : riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + (m + 1)) x
        (sigSum.toSection x) ≤
      (m + 1 : ℝ) * ∑ k ∈ Finset.range (m + 1),
        (4 ^ (m + 1) * (Module.finrank ℝ E : ℝ) ^ k *
          riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + ((m - k) + 1)) x
            ((iteratedCovGrad (I := I) g₀ 0 2 ((m - k) + 1) T).toSection x)) *
          riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + k) x
            ((iteratedCovGrad (I := I) g₀ 1 1 k
              (slotInsertEndoCc (I := I) (M := M) g₀ 0
                (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₁))).toSection x) := by
    rw [hsigToSection]
    refine le_trans (riemannianFiberNormSq_sum_le_card_mul (I := I) (M := M) g₀ 1 (1 + (m + 1)) x
      (Finset.range (m + 1)) (fun k =>
        (ccOperatorFieldComp (I := I) (M := M) g₀ 1 (1 + k) (1 + (m + 1))
        (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g₀ 1 1
          (slotInsertEndoCc (I := I) (M := M) g₀ 0
            (metricComparisonEndomorphismField (I := I) (M := M) g₁ g₀)) (m + 1) k)
        (iteratedCovGrad (I := I) g₀ 1 1 k
          (slotInsertEndoCc (I := I) (M := M) g₀ 0
            (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₁)))).toSection x)) ?_
    rw [Finset.card_range, Nat.cast_add, Nat.cast_one]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Finset.sum_le_sum
    intro k hk
    have hkm : k ≤ m := by rw [Finset.mem_range] at hk; omega
    rw [operatorFieldComposition_toSection]
    refine le_trans (riemannianFiberNormSq_compRS_le_mul (I := I) (M := M) g₀ 1 (1 + k)
      (1 + (m + 1)) x _ _) ?_
    apply mul_le_mul_of_nonneg_right
      (riemannianFiberNormSq_operatorFieldApplicationLeibnizPsi_recovery_le (I := I) (M := M) g₀ g₁ T htie m k hkm x)
      (riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 1 (1 + k) x _)
  rw [← hmi, operatorFieldComposition_toSection]
  refine le_trans (riemannianFiberNormSq_compRS_le_mul (I := I) (M := M) g₀ 1 (1 + (m + 1))
    (1 + (m + 1)) x _ _) ?_
  rw [riemannianFiberNormSq_slotExtendIter_eq (I := I) (M := M) g₀ 1 1 (m + 1)
    (slotInsertEndoCc (I := I) (M := M) g₀ 0 (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₁)) x]
  rw [show ((-sigSum).toSection x : TensorRSSpace 1 (1 + (m + 1)) I x) =
      -(sigSum.toSection x) from by rw [SmoothCcTensor.toSection_neg]; rfl]
  rw [DifferentialGeometry.TensorMetric.riemannianFiberNormSq_neg]
  exact mul_le_mul_of_nonneg_left hSigmaBound
    (mul_nonneg (by positivity)
      (riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 1 (1 + 0) x _))

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private lemma fiberNormSqComponent_slotInsertFULL
    (g₀ g₁ : SmoothRiemannianMetric I M) (x : M) {n : ℕ}
    (e : Fin n → TangentSpace I x)
    (K : Fin 1 → Fin n) (J : Fin 1 → Fin n) :
    fiberNormSqComponent (I := I) (M := M) g₀ x 1 1
        ((slotInsertEndoCc (I := I) (M := M) g₀ 0
          (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₁)).toSection x) n e K J =
      g₀.inner x (e (K 0)) (metricComparisonEndomorphism (I := I) g₀ g₁ x (e (J 0))) := by
  have hcomp : fiberNormSqComponent (I := I) (M := M) g₀ x 1 1
        ((slotInsertEndoCc (I := I) (M := M) g₀ 0
          (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₁)).toSection x) n e K J =
      Tensor0SSpace.toModel
        ((slotInsertEndomorphism (I := I) (M := M) 1 0 x (metricComparisonEndomorphism (I := I) g₀ g₁ x))
          (coframeS (I := I) (M := M) g₀ x 1 e K))
        (fun k => tangentSpaceModelContinuousLinearEquiv (I := I) x (e (J k))) := by
    unfold fiberNormSqComponent coframeS
    rfl
  rw [hcomp]
  rw [Tensor0SSpace.toModel_apply_tangent, slotInsertEndomorphism_apply_natural]
  rw [Tensor0SSpace.eval_eq, coframeS_apply, Fin.prod_univ_one, Function.update_self]

attribute [-instance] Tensor0SBundle.tensorRSSpaceNormedAddCommGroup
  Tensor0SBundle.tensorRSSpaceNormedSpace in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
    [BoundarylessManifold I M] [SigmaCompactSpace M] in
private lemma riemannianFiberNormSq_slotInsertFULL_zero_le
    (g₀ : SmoothRiemannianMetric I M) {δ₀ : ℝ} (_hδ₀0 : 0 ≤ δ₀) (hδ₀ : δ₀ < 1)
    (g₁ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2)
    (h : ∀ y v w, g₁.inner y v w =
      g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ T y v w)
    {δ : ℝ} (hδ : δ ≤ δ₀) (hδ0 : 0 ≤ δ)
    (hbound : metricCauchySchwarzBound (I := I) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g₀ 1 1 x
        ((slotInsertEndoCc (I := I) (M := M) g₀ 0
          (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₁)).toSection x) ≤
      ((Module.finrank ℝ E : ℝ)) ^ 2 * (1 / (1 - δ₀)) ^ 2 := by
  classical
  have hceil0 : 0 < 1 - δ₀ := by linarith
  have hcoeff : 0 < 1 - δ := by linarith
  obtain ⟨n, e, bse, hn, hbse, horth, hpars, hrepr_v, hsum⟩ :=
    exists_tangent_orthonormalBasisRS_with_norm_sum (I := I) (M := M) g₀ 0 2 x
  have hnE : n = Module.finrank ℝ E := by rw [hn]; rfl
  have hg₁ : ∀ (b : M) (u₁ u₂ : TangentSpace I b),
      g₁.inner b u₁ u₂ = g₀.inner b u₁ u₂ + ccTensorBilinSymm (I := I) g₀ T b u₁ u₂ :=
    fun b u₁ u₂ => h b u₁ u₂
  rw [riemannianFiberNormSq_eq_sum_component_sq_of_basis g₀ 1 1 x
    ((slotInsertEndoCc (I := I) (M := M) g₀ 0
      (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₁)).toSection x) e bse hnE hbse horth]
  have hinv_le : 1 / (1 - δ) ≤ 1 / (1 - δ₀) := by
    rw [div_le_div_iff₀ hcoeff hceil0]; linarith
  have hinv₀_nn : 0 ≤ 1 / (1 - δ₀) := by positivity
  have heach : ∀ (K J : Fin 1 → Fin n),
      (fiberNormSqComponent (I := I) (M := M) g₀ x 1 1
        ((slotInsertEndoCc (I := I) (M := M) g₀ 0
          (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₁)).toSection x) n e K J) ^ 2 ≤
        (1 / (1 - δ₀)) ^ 2 := by
    intro K J
    rw [fiberNormSqComponent_slotInsertFULL (I := I) (M := M) g₀ g₁ x e K J]
    set u : TangentSpace I x := metricComparisonEndomorphism (I := I) g₀ g₁ x (e (J 0)) with hu_def
    have hcs := metric_inner_cauchy_schwarz_sq (I := I) (M := M) g₀ x (e (K 0)) u
    have hKK : g₀.inner x (e (K 0)) (e (K 0)) = 1 := by rw [horth (K 0) (K 0)]; simp
    rw [hKK, one_mul] at hcs
    have hsfib := sqrt_inner_metricComparisonEndomorphism_le (I := I) g₀ g₁
      (ccTensorBilinSymm (I := I) g₀ T) hg₁ (by linarith : δ < 1) hδ0 hbound x (e (J 0))
    have hJJ : g₀.inner x (e (J 0)) (e (J 0)) = 1 := by rw [horth (J 0) (J 0)]; simp
    rw [hJJ, Real.sqrt_one, mul_one] at hsfib
    rw [← hu_def] at hsfib
    have huu_nn : 0 ≤ g₀.inner x u u := metric_inner_self_nonneg (I := I) (M := M) g₀ x u
    have hsqrt_eq : Real.sqrt (g₀.inner x u u) ^ 2 = g₀.inner x u u :=
      Real.sq_sqrt huu_nn
    have hsqrt_nn : 0 ≤ Real.sqrt (g₀.inner x u u) := Real.sqrt_nonneg _
    have huu_le : g₀.inner x u u ≤ (1 / (1 - δ₀)) ^ 2 := by
      rw [← hsqrt_eq]
      have hsfib' : Real.sqrt (g₀.inner x u u) ≤ 1 / (1 - δ₀) := le_trans hsfib hinv_le
      have := mul_self_le_mul_self hsqrt_nn hsfib'
      nlinarith [this, hsfib', hinv₀_nn]
    calc (g₀.inner x (e (K 0)) u) ^ 2
        ≤ g₀.inner x u u := hcs
      _ ≤ (1 / (1 - δ₀)) ^ 2 := huu_le
  calc ∑ K : Fin 1 → Fin n, ∑ J : Fin 1 → Fin n,
        (fiberNormSqComponent (I := I) (M := M) g₀ x 1 1
          ((slotInsertEndoCc (I := I) (M := M) g₀ 0
            (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₁)).toSection x) n e K J) ^ 2
      ≤ ∑ K : Fin 1 → Fin n, ∑ J : Fin 1 → Fin n, (1 / (1 - δ₀)) ^ 2 :=
        Finset.sum_le_sum (fun K _ => Finset.sum_le_sum (fun J _ => heach K J))
    _ = (Fintype.card (Fin 1 → Fin n) : ℝ) * (Fintype.card (Fin 1 → Fin n) : ℝ) *
        (1 / (1 - δ₀)) ^ 2 := by
        rw [Finset.sum_const, Finset.sum_const]
        simp only [Finset.card_univ, nsmul_eq_mul]
        ring
    _ = ((Module.finrank ℝ E : ℝ)) ^ 2 * (1 / (1 - δ₀)) ^ 2 := by
        simp only [Fintype.card_fun, Fintype.card_fin, pow_one]
        rw [← hnE]
        ring

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private lemma fiberNormSqComponent_slotInsertE
    (g₀ g₁ : SmoothRiemannianMetric I M) (x : M) {n : ℕ}
    (e : Fin n → TangentSpace I x)
    (K : Fin 1 → Fin n) (J : Fin 1 → Fin n) :
    fiberNormSqComponent (I := I) (M := M) g₀ x 1 1
        ((slotInsertEndoCc (I := I) (M := M) g₀ 0
          (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁)).toSection x) n e K J =
      g₀.inner x (e (K 0)) (metricComparisonDifferenceEndomorphism (I := I) g₀ g₁ x (e (J 0))) := by
  have hcomp : fiberNormSqComponent (I := I) (M := M) g₀ x 1 1
        ((slotInsertEndoCc (I := I) (M := M) g₀ 0
          (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁)).toSection x) n e K J =
      Tensor0SSpace.toModel
        ((slotInsertEndomorphism (I := I) (M := M) 1 0 x (metricComparisonDifferenceEndomorphism (I := I) g₀ g₁ x))
          (coframeS (I := I) (M := M) g₀ x 1 e K))
        (fun k => tangentSpaceModelContinuousLinearEquiv (I := I) x (e (J k))) := by
    unfold fiberNormSqComponent coframeS
    rfl
  rw [hcomp]
  rw [Tensor0SSpace.toModel_apply_tangent, slotInsertEndomorphism_apply_natural]
  rw [Tensor0SSpace.eval_eq, coframeS_apply, Fin.prod_univ_one, Function.update_self]

attribute [-instance] Tensor0SBundle.tensorRSSpaceNormedAddCommGroup
  Tensor0SBundle.tensorRSSpaceNormedSpace in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
    [BoundarylessManifold I M] [SigmaCompactSpace M] in
private lemma riemannianFiberNormSq_slotInsertE_zero_le
    (g₀ : SmoothRiemannianMetric I M) {δ₀ : ℝ} (_hδ₀0 : 0 ≤ δ₀) (hδ₀ : δ₀ < 1)
    (g₁ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2)
    (h : ∀ y v w, g₁.inner y v w =
      g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ T y v w)
    {δ : ℝ} (hδ : δ ≤ δ₀) (hδ0 : 0 ≤ δ)
    (hbound : metricCauchySchwarzBound (I := I) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g₀ 1 1 x
        ((slotInsertEndoCc (I := I) (M := M) g₀ 0
          (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁)).toSection x) ≤
      ((Module.finrank ℝ E : ℝ)) ^ 2 * (1 / (1 - δ₀)) ^ 2 := by
  classical
  have hceil0 : 0 < 1 - δ₀ := by linarith
  have hcoeff : 0 < 1 - δ := by linarith
  obtain ⟨n, e, bse, hn, hbse, horth, hpars, hrepr_v, hsum⟩ :=
    exists_tangent_orthonormalBasisRS_with_norm_sum (I := I) (M := M) g₀ 0 2 x
  have hnE : n = Module.finrank ℝ E := by rw [hn]; rfl
  have hg₁ : ∀ (b : M) (u₁ u₂ : TangentSpace I b),
      g₁.inner b u₁ u₂ = g₀.inner b u₁ u₂ + ccTensorBilinSymm (I := I) g₀ T b u₁ u₂ :=
    fun b u₁ u₂ => h b u₁ u₂
  rw [riemannianFiberNormSq_eq_sum_component_sq_of_basis g₀ 1 1 x
    ((slotInsertEndoCc (I := I) (M := M) g₀ 0
      (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁)).toSection x) e bse hnE hbse horth]
  have hinv₀_nn : 0 ≤ 1 / (1 - δ₀) := by positivity
  have hratio : δ / (1 - δ) ≤ 1 / (1 - δ₀) := by
    rw [div_le_div_iff₀ hcoeff hceil0]
    nlinarith [mul_le_mul_of_nonneg_left hδ hδ0, sq_nonneg (1 - δ)]
  have heach : ∀ (K J : Fin 1 → Fin n),
      (fiberNormSqComponent (I := I) (M := M) g₀ x 1 1
        ((slotInsertEndoCc (I := I) (M := M) g₀ 0
          (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁)).toSection x) n e K J) ^ 2 ≤
        (1 / (1 - δ₀)) ^ 2 := by
    intro K J
    rw [fiberNormSqComponent_slotInsertE (I := I) (M := M) g₀ g₁ x e K J]
    set u : TangentSpace I x := metricComparisonDifferenceEndomorphism (I := I) g₀ g₁ x (e (J 0)) with hu_def
    have hcs := metric_inner_cauchy_schwarz_sq (I := I) (M := M) g₀ x (e (K 0)) u
    have hKK : g₀.inner x (e (K 0)) (e (K 0)) = 1 := by rw [horth (K 0) (K 0)]; simp
    rw [hKK, one_mul] at hcs
    have hsfib := sqrt_inner_metricComparisonDifferenceEndomorphism_le (I := I) g₀ g₁
      (ccTensorBilinSymm (I := I) g₀ T) hg₁ (by linarith : δ < 1) hδ0 hbound x (e (J 0))
    have hJJ : g₀.inner x (e (J 0)) (e (J 0)) = 1 := by rw [horth (J 0) (J 0)]; simp
    rw [hJJ, Real.sqrt_one, mul_one] at hsfib
    rw [← hu_def] at hsfib
    have huu_nn : 0 ≤ g₀.inner x u u := metric_inner_self_nonneg (I := I) (M := M) g₀ x u
    have hsqrt_eq : Real.sqrt (g₀.inner x u u) ^ 2 = g₀.inner x u u :=
      Real.sq_sqrt huu_nn
    have hsqrt_nn : 0 ≤ Real.sqrt (g₀.inner x u u) := Real.sqrt_nonneg _
    have huu_le : g₀.inner x u u ≤ (1 / (1 - δ₀)) ^ 2 := by
      rw [← hsqrt_eq]
      have hsfib' : Real.sqrt (g₀.inner x u u) ≤ 1 / (1 - δ₀) := le_trans hsfib hratio
      have := mul_self_le_mul_self hsqrt_nn hsfib'
      nlinarith [this, hsfib', hinv₀_nn]
    calc (g₀.inner x (e (K 0)) u) ^ 2
        ≤ g₀.inner x u u := hcs
      _ ≤ (1 / (1 - δ₀)) ^ 2 := huu_le
  calc ∑ K : Fin 1 → Fin n, ∑ J : Fin 1 → Fin n,
        (fiberNormSqComponent (I := I) (M := M) g₀ x 1 1
          ((slotInsertEndoCc (I := I) (M := M) g₀ 0
            (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁)).toSection x) n e K J) ^ 2
      ≤ ∑ K : Fin 1 → Fin n, ∑ J : Fin 1 → Fin n, (1 / (1 - δ₀)) ^ 2 :=
        Finset.sum_le_sum (fun K _ => Finset.sum_le_sum (fun J _ => heach K J))
    _ = (Fintype.card (Fin 1 → Fin n) : ℝ) * (Fintype.card (Fin 1 → Fin n) : ℝ) *
        (1 / (1 - δ₀)) ^ 2 := by
        rw [Finset.sum_const, Finset.sum_const]
        simp only [Finset.card_univ, nsmul_eq_mul]
        ring
    _ = ((Module.finrank ℝ E : ℝ)) ^ 2 * (1 / (1 - δ₀)) ^ 2 := by
        simp only [Fintype.card_fun, Fintype.card_fin, pow_one]
        rw [← hnE]
        ring

omit [SigmaCompactSpace M] in
private theorem
    exists_metricComparisonEndomorphismField_jet_recursion
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ (A : ℝ) (B : ℕ → ℝ), 0 ≤ A ∧ (∀ m, 0 ≤ B m) ∧
      ∀ (g₀ g₁ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ y v w, g₁.inner y v w =
          g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ T y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hbound : metricCauchySchwarzBound (I := I) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
        (x : M),
        (riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + 0) x
            ((iteratedCovGrad (I := I) g₀ 1 1 0
              (slotInsertEndoCc (I := I) (M := M) g₀ 0
                (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₁))).toSection x) ≤ A) ∧
        (∀ m : ℕ,
          riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + (m + 1)) x
              ((iteratedCovGrad (I := I) g₀ 1 1 (m + 1)
                (slotInsertEndoCc (I := I) (M := M) g₀ 0
                  (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₁))).toSection x) ≤
            B m * ∑ k ∈ Finset.range (m + 1),
              riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + ((m - k) + 1)) x
                  ((iteratedCovGrad (I := I) g₀ 0 2 ((m - k) + 1) T).toSection x) *
                riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + k) x
                  ((iteratedCovGrad (I := I) g₀ 1 1 k
                    (slotInsertEndoCc (I := I) (M := M) g₀ 0
                      (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₁))).toSection x)) := by
  refine ⟨(Module.finrank ℝ E : ℝ) ^ 2 * (1 / (1 - δ₀)) ^ 2,
    fun m => (Module.finrank ℝ E : ℝ) ^ (m + 1) *
      ((Module.finrank ℝ E : ℝ) ^ 2 * (1 / (1 - δ₀)) ^ 2) *
      ((m : ℝ) + 1) * 4 ^ (m + 1) * (Module.finrank ℝ E : ℝ) ^ m,
    by positivity, fun m => by positivity, ?_⟩
  intro g₀ g₁ T htie δ hδ_le hδ0 hbound x
  have hδ₀0 : 0 ≤ δ₀ := le_trans hδ0 hδ_le
  refine ⟨?_, ?_⟩
  · rw [iteratedCovGrad_zero]
    exact riemannianFiberNormSq_slotInsertFULL_zero_le (I := I) (M := M) g₀ hδ₀0 hδ₀ g₁ T htie hδ_le hδ0 hbound x
  · intro m
    have hbase : riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + 0) x
        ((iteratedCovGrad (I := I) g₀ 1 1 0
          (slotInsertEndoCc (I := I) (M := M) g₀ 0
            (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₁))).toSection x) ≤
        (Module.finrank ℝ E : ℝ) ^ 2 * (1 / (1 - δ₀)) ^ 2 := by
      rw [iteratedCovGrad_zero]
      exact riemannianFiberNormSq_slotInsertFULL_zero_le (I := I) (M := M) g₀ hδ₀0 hδ₀ g₁ T htie hδ_le hδ0 hbound x
    have hgrid := riemannianFiberNormSq_iteratedCovGrad_SI_F_leibniz_grid_bound (I := I) (M := M) g₀ g₁ T htie m x
    refine le_trans hgrid ?_
    set SF0 : ℝ := riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + 0) x
      ((iteratedCovGrad (I := I) g₀ 1 1 0
        (slotInsertEndoCc (I := I) (M := M) g₀ 0
          (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₁))).toSection x) with hSF0
    have hSF0_nn : 0 ≤ SF0 := riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 1 (1 + 0) x _
    set S : ℝ := ∑ k ∈ Finset.range (m + 1),
      riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + ((m - k) + 1)) x
          ((iteratedCovGrad (I := I) g₀ 0 2 ((m - k) + 1) T).toSection x) *
        riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + k) x
          ((iteratedCovGrad (I := I) g₀ 1 1 k
            (slotInsertEndoCc (I := I) (M := M) g₀ 0
              (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₁))).toSection x) with hSdef
    have hsumbnd : (m + 1 : ℝ) * ∑ k ∈ Finset.range (m + 1),
          (4 ^ (m + 1) * (Module.finrank ℝ E : ℝ) ^ k *
            riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + ((m - k) + 1)) x
              ((iteratedCovGrad (I := I) g₀ 0 2 ((m - k) + 1) T).toSection x)) *
            riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + k) x
              ((iteratedCovGrad (I := I) g₀ 1 1 k
                (slotInsertEndoCc (I := I) (M := M) g₀ 0
                  (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₁))).toSection x)
        ≤ ((m : ℝ) + 1) * (4 ^ (m + 1) * (Module.finrank ℝ E : ℝ) ^ m * S) := by
      rw [hSdef]
      have hcast : (m + 1 : ℝ) = (m : ℝ) + 1 := by norm_num
      rw [hcast]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro k hk
      have hkm : k ≤ m := by rw [Finset.mem_range] at hk; omega
      have hTk_nn : 0 ≤ riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + ((m - k) + 1)) x
          ((iteratedCovGrad (I := I) g₀ 0 2 ((m - k) + 1) T).toSection x) :=
        riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + ((m - k) + 1)) x _
      have hSFk_nn : 0 ≤ riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + k) x
          ((iteratedCovGrad (I := I) g₀ 1 1 k
            (slotInsertEndoCc (I := I) (M := M) g₀ 0
              (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₁))).toSection x) :=
        riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 1 (1 + k) x _
      have hfk : (Module.finrank ℝ E : ℝ) ^ k ≤ (Module.finrank ℝ E : ℝ) ^ m :=
        pow_le_pow_right₀ (by
          have : Module.finrank ℝ E ≠ 0 := NeZero.ne _
          exact_mod_cast Nat.one_le_iff_ne_zero.mpr this) hkm
      calc (4 ^ (m + 1) * (Module.finrank ℝ E : ℝ) ^ k *
              riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + ((m - k) + 1)) x
                ((iteratedCovGrad (I := I) g₀ 0 2 ((m - k) + 1) T).toSection x)) *
              riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + k) x
                ((iteratedCovGrad (I := I) g₀ 1 1 k
                  (slotInsertEndoCc (I := I) (M := M) g₀ 0
                    (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₁))).toSection x)
          ≤ (4 ^ (m + 1) * (Module.finrank ℝ E : ℝ) ^ m *
              riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + ((m - k) + 1)) x
                ((iteratedCovGrad (I := I) g₀ 0 2 ((m - k) + 1) T).toSection x)) *
              riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + k) x
                ((iteratedCovGrad (I := I) g₀ 1 1 k
                  (slotInsertEndoCc (I := I) (M := M) g₀ 0
                    (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₁))).toSection x) := by
            apply mul_le_mul_of_nonneg_right _ hSFk_nn
            apply mul_le_mul_of_nonneg_right _ hTk_nn
            exact mul_le_mul_of_nonneg_left hfk (by positivity)
        _ = 4 ^ (m + 1) * (Module.finrank ℝ E : ℝ) ^ m *
              (riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + ((m - k) + 1)) x
                ((iteratedCovGrad (I := I) g₀ 0 2 ((m - k) + 1) T).toSection x) *
                riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + k) x
                  ((iteratedCovGrad (I := I) g₀ 1 1 k
                    (slotInsertEndoCc (I := I) (M := M) g₀ 0
                      (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₁))).toSection x)) := by
            ring
    have hStep : (Module.finrank ℝ E : ℝ) ^ (m + 1) * SF0 *
          ((m + 1 : ℝ) * ∑ k ∈ Finset.range (m + 1),
            (4 ^ (m + 1) * (Module.finrank ℝ E : ℝ) ^ k *
              riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + ((m - k) + 1)) x
                ((iteratedCovGrad (I := I) g₀ 0 2 ((m - k) + 1) T).toSection x)) *
              riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + k) x
                ((iteratedCovGrad (I := I) g₀ 1 1 k
                  (slotInsertEndoCc (I := I) (M := M) g₀ 0
                    (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₁))).toSection x))
        ≤ (Module.finrank ℝ E : ℝ) ^ (m + 1) *
            ((Module.finrank ℝ E : ℝ) ^ 2 * (1 / (1 - δ₀)) ^ 2) *
            ((m : ℝ) + 1) * 4 ^ (m + 1) * (Module.finrank ℝ E : ℝ) ^ m * S := by
      have hSnn : 0 ≤ S := by
        rw [hSdef]
        apply Finset.sum_nonneg
        intro k _
        exact mul_nonneg
          (riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + ((m - k) + 1)) x _)
          (riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 1 (1 + k) x _)
      have h1 : (Module.finrank ℝ E : ℝ) ^ (m + 1) * SF0 *
            ((m + 1 : ℝ) * ∑ k ∈ Finset.range (m + 1),
              (4 ^ (m + 1) * (Module.finrank ℝ E : ℝ) ^ k *
                riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + ((m - k) + 1)) x
                  ((iteratedCovGrad (I := I) g₀ 0 2 ((m - k) + 1) T).toSection x)) *
                riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + k) x
                  ((iteratedCovGrad (I := I) g₀ 1 1 k
                    (slotInsertEndoCc (I := I) (M := M) g₀ 0
                      (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₁))).toSection x))
          ≤ (Module.finrank ℝ E : ℝ) ^ (m + 1) *
              ((Module.finrank ℝ E : ℝ) ^ 2 * (1 / (1 - δ₀)) ^ 2) *
              (((m : ℝ) + 1) * (4 ^ (m + 1) * (Module.finrank ℝ E : ℝ) ^ m * S)) := by
        have hle1 : (Module.finrank ℝ E : ℝ) ^ (m + 1) * SF0 ≤
            (Module.finrank ℝ E : ℝ) ^ (m + 1) *
              ((Module.finrank ℝ E : ℝ) ^ 2 * (1 / (1 - δ₀)) ^ 2) :=
          mul_le_mul_of_nonneg_left (by rw [hSF0] at hbase ⊢; exact hbase) (by positivity)
        refine mul_le_mul hle1 hsumbnd ?_ (by positivity)
        apply mul_nonneg (by positivity)
        apply Finset.sum_nonneg
        intro k _
        refine mul_nonneg (mul_nonneg (by positivity)
          (riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + ((m - k) + 1)) x _)) ?_
        exact riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 1 (1 + k) x _
      refine le_trans h1 (le_of_eq ?_)
      ring
    refine le_trans hStep (le_of_eq ?_)
    rw [hSdef]

omit [SigmaCompactSpace M] in
theorem invDiff_zero_uniform
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ C : ℕ → ℝ, (∀ i, 0 ≤ C i) ∧
      ∀ (g₀ g₁ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ y v w, g₁.inner y v w =
          g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ T y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hbound : metricCauchySchwarzBound (I := I) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
        (i : ℕ) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + i) x
            ((iteratedCovGrad (I := I) g₀ 1 1 i
              (slotInsertEndoCc (I := I) (M := M) g₀ 0
                (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁))).toSection x) ≤
          C i * ∑ n ∈ Finset.range (i + 1),
            ∑ e ∈ Finset.Nat.antidiagonalTuple n i,
              ∏ m : Fin n,
                riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
                  ((iteratedCovGrad (I := I) g₀ 0 2 (e m) T).toSection x) := by
  obtain ⟨A, B, hA, hB, hrec⟩ :=
    exists_metricComparisonEndomorphismField_jet_recursion
      (I := I) (M := M) hδ₀
  refine ⟨fun i => (DifferentialGeometry.Combinatorics.recGridCS A B i).1 +
      (Module.finrank ℝ E : ℝ) ^ 2 * (1 / (1 - δ₀)) ^ 2,
    fun i => add_nonneg (DifferentialGeometry.Combinatorics.recGridCS_nonneg A B hA hB i).1
      (by positivity), ?_⟩
  intro g₀ g₁ T htie δ hδ_le hδ0 hbound i x
  obtain ⟨hbaseF, hstepF⟩ := hrec g₀ g₁ T htie hδ_le hδ0 hbound x
  have hδ₀0 : 0 ≤ δ₀ := le_trans hδ0 hδ_le
  have hD₀nn : 0 ≤ (Module.finrank ℝ E : ℝ) ^ 2 * (1 / (1 - δ₀)) ^ 2 := by positivity
  have hfullgrid := DifferentialGeometry.Combinatorics.antidiagonalTupleGrid_convolution_bound
    (fun j => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + j) x
      ((iteratedCovGrad (I := I) g₀ 0 2 j T).toSection x))
    (fun j => riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + j) x _)
    (fun k => riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + k) x
      ((iteratedCovGrad (I := I) g₀ 1 1 k
        (slotInsertEndoCc (I := I) (M := M) g₀ 0
          (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₁))).toSection x))
    A hA B hB hbaseF hstepF
  have hFULLeq : slotInsertEndoCc (I := I) (M := M) g₀ 0
        (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₁) =
      slotInsertEndoCc (I := I) (M := M) g₀ 0
          (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁) +
        slotInsertEndoCc (I := I) (M := M) g₀ 0
          (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₀) := by
    rw [metricComparisonEndomorphismField_eq_diff_add_self g₀ g₁ g₀]
    exact slotInsertEndoCc_add g₀ 0 _ _
  have hE0 : riemannianFiberNormSq (I := I) (M := M) g₀ 1 1 x
        ((slotInsertEndoCc (I := I) (M := M) g₀ 0
          (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁)).toSection x) ≤
      (Module.finrank ℝ E : ℝ) ^ 2 * (1 / (1 - δ₀)) ^ 2 :=
    riemannianFiberNormSq_slotInsertE_zero_le (I := I) (M := M) g₀ hδ₀0 hδ₀ g₁ T
      (fun y v w => htie y v w) hδ_le hδ0 hbound x
  rw [show (∑ n ∈ Finset.range (i + 1),
        ∑ e ∈ Finset.Nat.antidiagonalTuple n i,
          ∏ m : Fin n,
            riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
              ((iteratedCovGrad (I := I) g₀ 0 2 (e m) T).toSection x)) =
      DifferentialGeometry.Combinatorics.antidiagonalTupleGrid
        (fun j => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + j) x
          ((iteratedCovGrad (I := I) g₀ 0 2 j T).toSection x)) i from rfl]
  rcases i with _ | i'
  · rw [iteratedCovGrad_zero,
      DifferentialGeometry.Combinatorics.antidiagonalTupleGrid_zero, mul_one]
    refine le_trans hE0 ?_
    have hrc : 0 ≤ (DifferentialGeometry.Combinatorics.recGridCS A B 0).1 :=
      (DifferentialGeometry.Combinatorics.recGridCS_nonneg A B hA hB 0).1
    linarith
  · have hzero_id := iteratedCovGrad_slotInsert_self_eq_zero g₀ i'
    have hbridge : iteratedCovGrad (I := I) g₀ 1 1 (i' + 1)
          (slotInsertEndoCc (I := I) (M := M) g₀ 0
            (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁)) =
        iteratedCovGrad (I := I) g₀ 1 1 (i' + 1)
          (slotInsertEndoCc (I := I) (M := M) g₀ 0
            (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₁)) := by
      rw [hFULLeq, iteratedCovGrad_add, hzero_id, add_zero]
    rw [hbridge]
    refine le_trans (hfullgrid (i' + 1)) ?_
    refine mul_le_mul_of_nonneg_right ?_
      (DifferentialGeometry.Combinatorics.antidiagonalTupleGrid_nonneg
        (fun j => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + j) x
          ((iteratedCovGrad (I := I) g₀ 0 2 j T).toSection x))
        (fun j => riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + j) x _) (i' + 1))
    linarith

omit [SigmaCompactSpace M] in
theorem exists_metricComparisonDifferenceEndomorphismField_covariant_jet_bound
    (g₀ : SmoothRiemannianMetric I M) {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ C : ℕ → ℝ, (∀ i, 0 ≤ C i) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ y v w, g₁.inner y v w =
          g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ T y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hbound : metricCauchySchwarzBound (I := I) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
        (i : ℕ) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + i) x
            ((iteratedCovGrad (I := I) g₀ 1 1 i
              (slotInsertEndoCc (I := I) (M := M) g₀ 0
                (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁))).toSection x) ≤
          C i * ∑ n ∈ Finset.range (i + 1),
            ∑ e ∈ Finset.Nat.antidiagonalTuple n i,
              ∏ m : Fin n,
                riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
                  ((iteratedCovGrad (I := I) g₀ 0 2 (e m) T).toSection x) := by
  obtain ⟨C, hC, hbnd⟩ := invDiff_zero_uniform (I := I) (M := M) hδ₀
  exact ⟨C, hC, hbnd g₀⟩

omit [SigmaCompactSpace M] in
theorem invDiff_slot_uniform
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ C : ℕ → ℝ, (∀ i, 0 ≤ C i) ∧
      ∀ (g₀ g₁ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ y v w, g₁.inner y v w =
          g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ T y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hbound : metricCauchySchwarzBound (I := I) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
        (i : ℕ) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x
            ((iteratedCovGrad (I := I) g₀ 2 2 i
              (slotInsertEndoCc (I := I) (M := M) g₀ 1
                (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁))).toSection x) ≤
          C i * ∑ n ∈ Finset.range (i + 1),
            ∑ e ∈ Finset.Nat.antidiagonalTuple n i,
              ∏ m : Fin n,
                riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
                  ((iteratedCovGrad (I := I) g₀ 0 2 (e m) T).toSection x) := by
  obtain ⟨C, hC, hbnd⟩ :=
    invDiff_zero_uniform (I := I) (M := M) hδ₀
  refine ⟨fun i => (Module.finrank ℝ E : ℝ) * C i,
    fun i => mul_nonneg (Nat.cast_nonneg _) (hC i), ?_⟩
  intro g₀ g₁ T htie δ hδ_le hδ0 hbound i x
  have h2862 := riemannianFiberNormSq_iteratedCovGrad_slotInsertEndoCc_le_endo (E := E) (I := I) (M := M) g₀ 1
    (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁) i x
  rw [pow_one] at h2862
  refine le_trans h2862 ?_
  have hchild := hbnd g₀ g₁ T htie hδ_le hδ0 hbound i x
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hchild (Nat.cast_nonneg _)

omit [SigmaCompactSpace M] in
theorem exists_metricComparisonDifferenceEndomorphismField_slot_covariant_jet_bound
    (g₀ : SmoothRiemannianMetric I M) {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ C : ℕ → ℝ, (∀ i, 0 ≤ C i) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ y v w, g₁.inner y v w =
          g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ T y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hbound : metricCauchySchwarzBound (I := I) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
        (i : ℕ) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x
            ((iteratedCovGrad (I := I) g₀ 2 2 i
              (slotInsertEndoCc (I := I) (M := M) g₀ 1
                (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁))).toSection x) ≤
          C i * ∑ n ∈ Finset.range (i + 1),
            ∑ e ∈ Finset.Nat.antidiagonalTuple n i,
              ∏ m : Fin n,
                riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
                  ((iteratedCovGrad (I := I) g₀ 0 2 (e m) T).toSection x) := by
  obtain ⟨C, hC, hbnd⟩ := invDiff_slot_uniform (I := I) (M := M) hδ₀
  exact ⟨C, hC, hbnd g₀⟩

omit [SigmaCompactSpace M] in
theorem invDiff_grid_uniform
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ C : ℕ → ℝ, (∀ i, 0 ≤ C i) ∧
      ∀ (g₀ g₁ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ y v w, g₁.inner y v w =
          g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ T y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hbound : metricCauchySchwarzBound (I := I) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
        (i : ℕ) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x
            ((iteratedCovGrad (I := I) g₀ 2 2 i
              (inverseMetricDifferenceSlotCoefficient (I := I) g₀ g₁)).toSection x) ≤
          C i * ∑ n ∈ Finset.range (i + 1),
            ∑ e ∈ Finset.Nat.antidiagonalTuple n i,
              ∏ m : Fin n,
                riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
                  ((iteratedCovGrad (I := I) g₀ 0 2 (e m) T).toSection x) := by
  obtain ⟨C, hC, hbnd⟩ := invDiff_slot_uniform (I := I) (M := M) hδ₀
  refine ⟨C, hC, fun g₀ g₁ T htie δ hδ_le hδ0 hbound i x => ?_⟩
  rw [inverseMetricDifferenceSlotCoefficient_eq_slotInsertEndoCc (E := E) (I := I) g₀ g₁]
  exact hbnd g₀ g₁ T htie hδ_le hδ0 hbound i x

omit [SigmaCompactSpace M] in
theorem riemannianFiberNormSq_iteratedCovGrad_inverseMetricDifferenceSlotCoefficient_diagonalProductGrid_le
    (g₀ : SmoothRiemannianMetric I M) {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ C : ℕ → ℝ, (∀ i, 0 ≤ C i) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ y v w, g₁.inner y v w =
          g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ T y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hbound : metricCauchySchwarzBound (I := I) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
        (i : ℕ) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x
            ((iteratedCovGrad (I := I) g₀ 2 2 i
              (inverseMetricDifferenceSlotCoefficient (I := I) g₀ g₁)).toSection x) ≤
          C i * ∑ n ∈ Finset.range (i + 1),
            ∑ e ∈ Finset.Nat.antidiagonalTuple n i,
              ∏ m : Fin n,
                riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
                  ((iteratedCovGrad (I := I) g₀ 0 2 (e m) T).toSection x) := by
  obtain ⟨C, hC, hbnd⟩ := invDiff_grid_uniform (I := I) (M := M) hδ₀
  exact ⟨C, hC, hbnd g₀⟩

end Spectral
end Analysis
end DifferentialGeometry

end
