/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Perturbation.GramDifference
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.TensorHilbert.RicciDeTurck.Remainder.Coefficient.L2JetMoser
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.LieHigherOrderCoefficientField
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.ConnectionDifference.RecoveryEndomorphismJetBounds
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.ConnectionDifference.JetTower
import ReasLib.Geometry.DifferentialGeometry.Geometry.Metric.DeTurck.ConnectionDifference.Identities
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Iterated.Linear
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.ConnectionDifference.LoweredCoefficient
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.TensorHilbert.DeTurckLie.FirstOrderTerm.ConnectionDifferenceBounds

open DifferentialGeometry.TensorMetric
  (riemannianFiberNormSq riemannianFiberNormSq_nonneg)
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature

noncomputable section

open MeasureTheory Set Filter Topology Bundle Manifold DifferentialGeometry.Tensor0SBundle
    ContinuousLinearMap
open DifferentialGeometry.TensorMultilinear
open scoped ENNReal NNReal BigOperators Manifold ContDiff

namespace DifferentialGeometry.Analysis.Sobolev

open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Analysis.Sobolev
    DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Spectral.DeTurck
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.PDE.DeTurck.RicciLinearization (metricPerturbationPath convexPerturbation
  convexPerturbation_gFibreOpBound metricPerturbationPath_inner_of_mem Icc_subset_metricPerturbationPathDomain)
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert (g0FlatCLM metricComparisonEndomorphism
  metricComparisonEndomorphism_apply metricComparisonEndomorphism_eq_diff_add_id metricComparisonDifferenceEndomorphism
  cotangentToDual_g0FlatCLM inverseMetricSharpFib_g0FlatCLM)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

private def bilinearConnectionDifferenceLoweredField (g₀ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
    (gA gB : SmoothRiemannianMetric I M) :
    Tensor0SBundle.Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) ∞ 3 :=
  letI := Tensor0SBundle.tensor0SBundleTopology (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) 3
  ⟨fun x => ccBilinConnectionDifferenceLoweredFib (I := I) g₀ P gA gB x,
    ccBilinConnectionDifferenceLoweredFib_contMDiff (I := I) g₀ P gA gB⟩

def bilinearConnectionDifferenceLoweredCoefficient (g₀ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
    (gA gB : SmoothRiemannianMetric I M) : SmoothCcTensor g₀ 0 3 where
  toSection :=
    MixedSection.fromMultilinearSection (𝕜 := ℝ) (F := E) (IB := I)
      (E := (TangentSpace I : M → Type _)) ∞ (bilinearConnectionDifferenceLoweredField (I := I) (M := M) g₀ P gA gB)
  hasCompactSupport := HasCompactSupport.of_compactSpace _

omit [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
lemma lieFirstOrder_kappa_unitModel_apply (g₀ g₁ g_bg : SmoothRiemannianMetric I M) (x : M)
    (m : Fin 3 → E) :
    unitModel (I := I) (M := M) g₀ 3 (deTurckLieFirstOrderBackgroundLoweredConnectionDifference (I := I) (M := M) g₀ g₁ g_bg) x m =
      g₁.inner x
        (PDE.DeTurck.connectionDifference (I := I) g_bg g₁ x
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 0))
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 1)))
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 2)) := by
  rw [unitModel]
  rw [show (deTurckLieFirstOrderBackgroundLoweredConnectionDifference (I := I) (M := M) g₀ g₁ g_bg).toSection x
      (unitTensor (I := I) (M := M) x) =
      (MixedSection.eval₀ (F := E) (E := (TangentSpace I : M → Type _)) x).smulRight
          (DifferentialGeometry.Geometry.Connection.metricLoweredConnectionDifferenceField (I := I) g₁ g_bg x)
          (ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 => TangentSpace I x) (1 : ℝ))
      from rfl]
  rw [ContinuousLinearMap.smulRight_apply, MixedSection.eval₀_apply,
    ContinuousMultilinearMap.constOfIsEmpty_apply, one_smul]
  rfl

omit [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem bilinearConnectionDifferenceLoweredCoefficient_unitModel_apply (g₀ : SmoothRiemannianMetric I M)
    (P : SmoothCcTensor g₀ 0 2) (gA gB : SmoothRiemannianMetric I M) (x : M)
    (m : Fin 3 → E) :
    unitModel (I := I) (M := M) g₀ 3 (bilinearConnectionDifferenceLoweredCoefficient (I := I) (M := M) g₀ P gA gB) x m =
      ccTensorBilinSymm (I := I) g₀ P x
        (PDE.DeTurck.connectionDifference (I := I) gA gB x
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 0))
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 1)))
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 2)) := by
  rw [unitModel]
  rw [show (bilinearConnectionDifferenceLoweredCoefficient (I := I) (M := M) g₀ P gA gB).toSection x
      (unitTensor (I := I) (M := M) x) =
      (MixedSection.eval₀ (F := E) (E := (TangentSpace I : M → Type _)) x).smulRight
          (bilinearConnectionDifferenceLoweredField (I := I) (M := M) g₀ P gA gB x)
          (ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 => TangentSpace I x) (1 : ℝ))
      from rfl]
  rw [ContinuousLinearMap.smulRight_apply, MixedSection.eval₀_apply,
    ContinuousMultilinearMap.constOfIsEmpty_apply, one_smul]
  exact ccBilinConnectionDifferenceLoweredFib_toModel (I := I) g₀ P gA gB x m

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem bilinearConnectionDifferenceLoweredCoefficient_sub (g₀ : SmoothRiemannianMetric I M)
    (P Q : SmoothCcTensor g₀ 0 2) (gA gB : SmoothRiemannianMetric I M) :
    bilinearConnectionDifferenceLoweredCoefficient g₀ (P - Q) gA gB =
      bilinearConnectionDifferenceLoweredCoefficient g₀ P gA gB -
        bilinearConnectionDifferenceLoweredCoefficient g₀ Q gA gB := by
  apply smoothCcTensor_ext_of_unitModel g₀
  intro x
  apply ContinuousMultilinearMap.ext
  intro m
  rw [unitModel_sub, sub_apply, bilinearConnectionDifferenceLoweredCoefficient_unitModel_apply, bilinearConnectionDifferenceLoweredCoefficient_unitModel_apply, bilinearConnectionDifferenceLoweredCoefficient_unitModel_apply, ccTensorBilinSymm_sub]

private def metricConnectionDifferenceLoweredField (g₁ g_bg : SmoothRiemannianMetric I M) :
    Tensor0SBundle.Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) ∞ 3 :=
  letI := Tensor0SBundle.tensor0SBundleTopology (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) 3
  ⟨fun x => metricConnectionDifferenceLoweredFib (I := I) g₁ g₁ g_bg x,
    metricConnectionDifferenceLoweredFib_contMDiff (I := I) g₁ g₁ g_bg⟩

def metricConnectionDifferenceLoweredCoefficient (g₀ g₁ g_bg : SmoothRiemannianMetric I M) :
    SmoothCcTensor g₀ 0 3 where
  toSection :=
    MixedSection.fromMultilinearSection (𝕜 := ℝ) (F := E) (IB := I)
      (E := (TangentSpace I : M → Type _)) ∞ (metricConnectionDifferenceLoweredField (I := I) g₁ g_bg)
  hasCompactSupport := HasCompactSupport.of_compactSpace _

omit [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
lemma metricConnectionDifferenceLoweredCoefficient_fiber (g₀ g₁ gB : SmoothRiemannianMetric I M) (x : M) :
    (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 3 I x from
      (metricConnectionDifferenceLoweredCoefficient g₀ g₁ gB).toSection x)
      (unitTensor x) =
      metricConnectionDifferenceLoweredFib g₁ g₁ gB x := by
  rw [show (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 3 I x from
      (metricConnectionDifferenceLoweredCoefficient g₀ g₁ gB).toSection x)
      (unitTensor x) =
      (MixedSection.eval₀ (F := E) (E := (TangentSpace I : M → Type _)) x).smulRight
          (metricConnectionDifferenceLoweredField g₁ gB x)
          (ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 => TangentSpace I x) (1 : ℝ))
      from rfl]
  rw [ContinuousLinearMap.smulRight_apply, MixedSection.eval₀_apply,
    ContinuousMultilinearMap.constOfIsEmpty_apply, one_smul]
  rfl

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] in
theorem metricConnectionDifferenceLoweredCoefficient_unitModel_apply
    (g₀ g₁ g_bg : SmoothRiemannianMetric I M) (x : M)
    (m : Fin 3 → E) :
    unitModel g₀ 3
        (metricConnectionDifferenceLoweredCoefficient g₀ g₁ g_bg) x m =
      g₁.inner x
        (PDE.DeTurck.connectionDifference g₁ g_bg x
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 0))
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 1)))
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 2)) := by
  rw [unitModel, metricConnectionDifferenceLoweredCoefficient_fiber]
  exact metricConnectionDifferenceLoweredFib_toModel g₁ g₁ g_bg x m

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] in
theorem metricConnectionDifferenceLoweredCoefficient_eq_neg_kappa
    (g₀ g₁ g_bg : SmoothRiemannianMetric I M) :
    metricConnectionDifferenceLoweredCoefficient g₀ g₁ g_bg =
      -deTurckLieFirstOrderBackgroundLoweredConnectionDifference g₀ g₁ g_bg := by
  apply smoothCcTensor_ext_of_unitModel g₀
  intro x
  apply ContinuousMultilinearMap.ext
  intro m
  rw [unitModel_neg, neg_apply,
    metricConnectionDifferenceLoweredCoefficient_unitModel_apply,
    lieFirstOrder_kappa_unitModel_apply, PDE.DeTurck.connectionDifference_antisymm g₁ g_bg,
    map_neg, neg_apply]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] in
theorem metricConnectionDifferenceLoweredCoefficient_base (g₀ gB : SmoothRiemannianMetric I M) :
    metricConnectionDifferenceLoweredCoefficient g₀ g₀ gB =
      -metricLoweredConnectionDifferenceCoefficient g₀ gB := by
  exact metricConnectionDifferenceLoweredCoefficient_eq_neg_kappa g₀ g₀ gB

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem metricConnectionDifferenceLoweredCoefficient_add (g₀ g₁ gB : SmoothRiemannianMetric I M)
    (P : SmoothCcTensor g₀ 0 2)
    (htie : ∀ (y : M) (v w : TangentSpace I y),
      g₁.inner y v w = g₀.inner y v w +
        ccTensorBilinSymm g₀ P y v w) :
    metricConnectionDifferenceLoweredCoefficient g₀ g₁ gB =
      metricConnectionDifferenceLoweredCoefficient g₀ g₁ g₀ +
        metricConnectionDifferenceLoweredCoefficient g₀ g₀ gB +
        bilinearConnectionDifferenceLoweredCoefficient g₀ P g₀ gB := by
  apply smoothCcTensor_ext_of_unitModel g₀
  intro x
  apply ContinuousMultilinearMap.ext
  intro m
  let v : Fin 3 → TangentSpace I x := fun i =>
    (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m i)
  simp only [unitModel_add, add_apply]
  rw [metricConnectionDifferenceLoweredCoefficient_unitModel_apply g₀ g₁ gB x m,
    metricConnectionDifferenceLoweredCoefficient_unitModel_apply g₀ g₁ g₀ x m,
    metricConnectionDifferenceLoweredCoefficient_unitModel_apply g₀ g₀ gB x m,
    bilinearConnectionDifferenceLoweredCoefficient_unitModel_apply g₀ P g₀ gB x m]
  rw [htie x (PDE.DeTurck.connectionDifference g₁ gB x (v 0) (v 1)) (v 2)]
  rw [PDE.DeTurck.connectionDifference_cocycle g₀ g₁ gB x (v 0) (v 1)]
  rw [htie x (PDE.DeTurck.connectionDifference g₁ g₀ x (v 0) (v 1)) (v 2)]
  rw [map_add (g₀.inner x), map_add (ccTensorBilinSymm g₀ P x)]
  rw [add_apply, add_apply]
  ring

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem metricConnectionDifferenceLoweredCoefficient_decomp
    (g₀ g₁ gB : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
    (htie : ∀ (y : M) (v w : TangentSpace I y),
      g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm g₀ P y v w) :
    metricConnectionDifferenceLoweredCoefficient g₀ g₁ gB =
      metricConnectionDifferenceLoweredCoefficient g₀ g₁ g₀ -
        metricLoweredConnectionDifferenceCoefficient g₀ gB +
        bilinearConnectionDifferenceLoweredCoefficient g₀ P g₀ gB := by
  rw [metricConnectionDifferenceLoweredCoefficient_add g₀ g₁ gB P htie, metricConnectionDifferenceLoweredCoefficient_base, sub_eq_add_neg]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem metricConnectionDifferenceLoweredCoefficient_self_sub
    (g₀ g₁ gB : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
    (htie : ∀ (y : M) (v w : TangentSpace I y),
      g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm g₀ P y v w) :
    metricConnectionDifferenceLoweredCoefficient g₀ g₁ g₀ -
        metricConnectionDifferenceLoweredCoefficient g₀ g₁ gB =
      metricLoweredConnectionDifferenceCoefficient g₀ gB -
        bilinearConnectionDifferenceLoweredCoefficient g₀ P g₀ gB := by
  rw [metricConnectionDifferenceLoweredCoefficient_decomp
    g₀ g₁ gB P htie]
  abel


omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma koszulCovecCc_unitModel_eq_connectionDifference_inner
    (g₀ g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
    (htie : ∀ (y : M) (v w : TangentSpace I y),
      g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm g₀ P y v w)
    (x : M) (a b c : TangentSpace I x) :
    unitModel g₀ 3 (koszulCovecCc g₀ P) x
        ![tangentSpaceModelContinuousLinearEquiv (I := I) x c,
          tangentSpaceModelContinuousLinearEquiv (I := I) x a,
          tangentSpaceModelContinuousLinearEquiv (I := I) x b] =
      g₁.inner x (PDE.DeTurck.connectionDifference g₁ g₀ x a b) c := by
  rw [koszulCovecCc_unitModel g₀ P x a b c]
  rw [connectionDifferenceInner_g1_eq_half_covGrad_ccTensor02Symm g₀ g₁ P htie x a b c]
  rfl

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem metricConnectionDifferenceLoweredCoefficient_self_eq_koszulCovecCc (g₀ g₁ : SmoothRiemannianMetric I M)
    (P : SmoothCcTensor g₀ 0 2)
    (htie : ∀ (y : M) (v w : TangentSpace I y),
      g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm g₀ P y v w) :
    metricConnectionDifferenceLoweredCoefficient g₀ g₁ g₀ =
      domDomCongrSection g₀ (finRotate 3).symm
        (koszulCovecCc g₀ P) := by
  apply smoothCcTensor_ext_of_unitModel g₀
  intro x
  apply ContinuousMultilinearMap.ext
  intro m
  rw [metricConnectionDifferenceLoweredCoefficient_unitModel_apply g₀ g₁ g₀ x m]
  rw [domDomCongrSection_unitModel g₀ (finRotate 3).symm
    (koszulCovecCc g₀ P) x]
  rw [ContinuousMultilinearMap.domDomCongr_apply]
  have hargs :
      (fun i => m ((finRotate 3).symm i)) = ![m 2, m 0, m 1] := by
    funext i
    fin_cases i
    · change m ((finRotate 3).symm 0) = m 2
      rw [show (finRotate 3).symm (0 : Fin 3) = 2 by decide]
    · change m ((finRotate 3).symm 1) = m 0
      rw [show (finRotate 3).symm (1 : Fin 3) = 0 by decide]
    · change m ((finRotate 3).symm 2) = m 1
      rw [show (finRotate 3).symm (2 : Fin 3) = 1 by decide]
  rw [hargs]
  simpa using (koszulCovecCc_unitModel_eq_connectionDifference_inner
    g₀ g₁ P htie x
      ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 0))
      ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 1))
      ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 2))).symm

omit [NeZero (Module.finrank ℝ E)] in
/-- Summation of the Koszul estimate loses one derivative, at every order. -/
theorem covariantJetNormSq_koszulCovecCc_le
    (g : SmoothRiemannianMetric I M) (m : ℕ) (P : SmoothCcTensor g 0 2) :
    covariantJetNormSq g m (koszulCovecCc g P) ≤ covariantJetNormSq g (m + 1) P := by
  unfold covariantJetNormSq
  rw [Finset.sum_range_succ' (fun i => ‖iteratedCovGrad g 0 2 i P‖ ^ 2) (m + 1)]
  exact (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _)
    (DifferentialGeometry.Analysis.Parabolic.TensorSpectral.norm_iteratedCovGrad_koszulCovecCc_le g P i) 2).trans
    (le_add_of_nonneg_right (sq_nonneg _))

omit [NeZero (Module.finrank ℝ E)] in
theorem covariantJetNormSq_metricConnectionDifferenceLoweredCoefficient_self_le
    (g gm : SmoothRiemannianMetric I M) (m : ℕ) (T : SmoothCcTensor g 0 2)
    (htie : ∀ (y : M) (v w : TangentSpace I y),
      gm.inner y v w = g.inner y v w + ccTensorBilinSymm g T y v w) :
    covariantJetNormSq g m (metricConnectionDifferenceLoweredCoefficient g gm g) ≤
      covariantJetNormSq g (m + 1) T := by
  rw [metricConnectionDifferenceLoweredCoefficient_self_eq_koszulCovecCc g gm T htie, covariantJetNormSq_domDomCongrSection]
  exact covariantJetNormSq_koszulCovecCc_le g m T

omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
private theorem bilinearConnectionDifferenceLoweredCoefficient_raise_eq (g₀ : SmoothRiemannianMetric I M)
    (P : SmoothCcTensor g₀ 0 2) (gA gB : SmoothRiemannianMetric I M)
    (Ψc : SmoothCcTensor g₀ 1 2)
    (hΨc : ∀ x : M, Ψc.toSection x = connectionDifferenceFib (I := I) gA gB x) :
    cometricRaiseSlot0Field (I := I) (M := M) g₀ 1
        (domDomCongrSection (I := I) g₀ (finRotate 3)
          (bilinearConnectionDifferenceLoweredCoefficient (I := I) (M := M) g₀ P gA gB)) =
      ccOperatorFieldComp (I := I) (M := M) g₀ 1 1 2 Ψc
        (cometricRaiseSlot0Field (I := I) (M := M) g₀ 0
          (ccTensor02Symm (I := I) (M := M) g₀ P)) := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  rw [cometricRaiseSlot0Field_toSection, operatorFieldComposition_toSection]
  apply tensorRSSpace_ext 1 2 x
  intro om
  apply ContinuousMultilinearMap.ext
  intro YZ
  set u : TangentSpace I x := inverseMetricSharpFib (I := I) g₀ x om with hu
  set D : Tensor0SSpace 3 I x :=
    (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 3 I x from
      (domDomCongrSection (I := I) g₀ (finRotate 3)
        (bilinearConnectionDifferenceLoweredCoefficient (I := I) (M := M) g₀ P gA gB)).toSection x)
      (unitTensor (I := I) (M := M) x) with hDdef
  have hLHS : Tensor0SSpace.eval
      ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 2 I x from
        cometricRaiseSlot0Fib (I := I) g₀ 1 x D) om) YZ =
      ccTensorBilinSymm (I := I) g₀ P x
        (PDE.DeTurck.connectionDifference (I := I) gA gB x (YZ 0) (YZ 1)) u := by
    rw [Tensor0SSpace.eval_eq, cometricRaiseSlot0Fib_clm_apply (I := I) g₀ 1 x D om]
    rw [show (Tensor0SBundle.interiorProduct (𝕜 := ℝ) (I := I) (1 + 1) x
            (inverseMetricSharpFib (I := I) g₀ x om) D YZ : ℝ) =
        Tensor0SSpace.toModel
          (Tensor0SBundle.interiorProduct (𝕜 := ℝ) (I := I) (1 + 1) x
            (inverseMetricSharpFib (I := I) g₀ x om) D)
          (fun k => tangentSpaceModelContinuousLinearEquiv (I := I) x (YZ k)) from by
      rw [Tensor0SSpace.toModel_apply_tangent, Tensor0SSpace.eval_eq]]
    rw [Tensor0SBundle.toModel_interiorProduct_apply_tangent (I := I) (M := M) (1 + 1) x
      (inverseMetricSharpFib (I := I) g₀ x om) D YZ, ← hu]
    have hum : unitModel (I := I) (M := M) g₀ 3
        (domDomCongrSection (I := I) g₀ (finRotate 3)
          (bilinearConnectionDifferenceLoweredCoefficient (I := I) (M := M) g₀ P gA gB)) x =
        Tensor0SSpace.toModel D := rfl
    rw [show Tensor0SSpace.toModel D
        (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x u)
          (fun k => tangentSpaceModelContinuousLinearEquiv (I := I) x (YZ k))) =
          unitModel (I := I) (M := M) g₀ 3
            (domDomCongrSection (I := I) g₀ (finRotate 3)
              (bilinearConnectionDifferenceLoweredCoefficient (I := I) (M := M) g₀ P gA gB)) x
            ![tangentSpaceModelContinuousLinearEquiv (I := I) x u,
              tangentSpaceModelContinuousLinearEquiv (I := I) x (YZ 0),
              tangentSpaceModelContinuousLinearEquiv (I := I) x (YZ 1)] from by
      rw [hum]; congr 1; funext k; fin_cases k <;> rfl]
    rw [domDomCongrSection_unitModel, ContinuousMultilinearMap.domDomCongr_apply]
    rw [show (fun i => (![tangentSpaceModelContinuousLinearEquiv (I := I) x u,
        tangentSpaceModelContinuousLinearEquiv (I := I) x (YZ 0),
        tangentSpaceModelContinuousLinearEquiv (I := I) x (YZ 1)] : Fin 3 → E)
        ((finRotate 3) i)) =
          ![tangentSpaceModelContinuousLinearEquiv (I := I) x (YZ 0),
            tangentSpaceModelContinuousLinearEquiv (I := I) x (YZ 1),
            tangentSpaceModelContinuousLinearEquiv (I := I) x u] from by
      funext i; fin_cases i <;> rfl]
    rw [bilinearConnectionDifferenceLoweredCoefficient_unitModel_apply (I := I) (M := M) g₀ P gA gB x
      ![tangentSpaceModelContinuousLinearEquiv (I := I) x (YZ 0),
        tangentSpaceModelContinuousLinearEquiv (I := I) x (YZ 1),
        tangentSpaceModelContinuousLinearEquiv (I := I) x u]]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons, ContinuousLinearEquiv.symm_apply_apply]
  have hRHS : Tensor0SSpace.eval
      (((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 2 I x from Ψc.toSection x).comp
        (show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 1 I x from
          (cometricRaiseSlot0Field (I := I) (M := M) g₀ 0
            (ccTensor02Symm (I := I) (M := M) g₀ P)).toSection x)) om) YZ =
      ccTensorBilinSymm (I := I) g₀ P x u
        (PDE.DeTurck.connectionDifference (I := I) gA gB x (YZ 0) (YZ 1)) := by
    rw [Tensor0SSpace.eval_eq]
    rw [ContinuousLinearMap.comp_apply]
    rw [show (show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 2 I x from Ψc.toSection x) =
        (show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 2 I x from
          connectionDifferenceFib (I := I) gA gB x) from by rw [hΨc x]]
    rw [connectionDifferenceFib_apply_eval]
    set om' : Tensor0SSpace 1 I x :=
      (show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 1 I x from
        (cometricRaiseSlot0Field (I := I) (M := M) g₀ 0
          (ccTensor02Symm (I := I) (M := M) g₀ P)).toSection x) om with hom'
    rw [show om' (fun _ : Fin 1 => PDE.DeTurck.connectionDifference (I := I) gA gB x (YZ 0) (YZ 1)) =
        Tensor0SSpace.toModel om'
          (fun _ : Fin 1 =>
            tangentSpaceModelContinuousLinearEquiv (I := I) x
              (PDE.DeTurck.connectionDifference (I := I) gA gB x (YZ 0) (YZ 1))) from by
      rw [Tensor0SSpace.toModel_apply_tangent, Tensor0SSpace.eval_eq]]
    rw [hom']
    rw [show (show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 1 I x from
        (cometricRaiseSlot0Field (I := I) (M := M) g₀ 0
          (ccTensor02Symm (I := I) (M := M) g₀ P)).toSection x) om =
        cometricRaiseSlot0Fib (I := I) g₀ 0 x
          ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 2 I x from
            (ccTensor02Symm (I := I) (M := M) g₀ P).toSection x)
            (unitTensor (I := I) (M := M) x)) om from by
      rw [cometricRaiseSlot0Field_toSection]]
    rw [cometricRaiseSlot0Fib_clm_apply (I := I) g₀ 0 x _ om]
    rw [Tensor0SBundle.toModel_interiorProduct_apply_tangent (I := I) (M := M) 1 x
      (inverseMetricSharpFib (I := I) g₀ x om) _
      (fun _ : Fin 1 => PDE.DeTurck.connectionDifference (I := I) gA gB x (YZ 0) (YZ 1))]
    rw [← hu]
    rw [show Tensor0SSpace.toModel
          ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 2 I x from
            (ccTensor02Symm (I := I) (M := M) g₀ P).toSection x)
            (unitTensor (I := I) (M := M) x))
          (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x u)
            (fun _ => tangentSpaceModelContinuousLinearEquiv (I := I) x
              (PDE.DeTurck.connectionDifference (I := I) gA gB x (YZ 0) (YZ 1)))) =
        unitModel (I := I) (M := M) g₀ 2 (ccTensor02Symm (I := I) (M := M) g₀ P) x
          ![tangentSpaceModelContinuousLinearEquiv (I := I) x u,
            tangentSpaceModelContinuousLinearEquiv (I := I) x
              (PDE.DeTurck.connectionDifference (I := I) gA gB x (YZ 0) (YZ 1))] from by
      rw [unitModel]; congr 1; funext k; fin_cases k <;> rfl]
    have hunit := unitModel_eq_ccTensorBilin (I := I) (M := M) g₀
      (ccTensor02Symm (I := I) (M := M) g₀ P) x u
      (PDE.DeTurck.connectionDifference (I := I) gA gB x (YZ 0) (YZ 1))
    change unitModel (I := I) (M := M) g₀ 2
        (ccTensor02Symm (I := I) (M := M) g₀ P) x
        ![tangentSpaceModelContinuousLinearEquiv (I := I) x u,
          tangentSpaceModelContinuousLinearEquiv (I := I) x
            (PDE.DeTurck.connectionDifference (I := I) gA gB x (YZ 0) (YZ 1))] = _ at hunit
    rw [hunit]
    rw [smoothCcTensorBilinForm_ccTensor02Symm (I := I) (M := M) g₀ P x u
      (PDE.DeTurck.connectionDifference (I := I) gA gB x (YZ 0) (YZ 1))]
  change Tensor0SSpace.eval
      ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 2 I x from
        cometricRaiseSlot0Fib (I := I) g₀ 1 x D) om) YZ =
    Tensor0SSpace.eval
      (((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 2 I x from Ψc.toSection x).comp
        (show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 1 I x from
          (cometricRaiseSlot0Field (I := I) (M := M) g₀ 0
            (ccTensor02Symm (I := I) (M := M) g₀ P)).toSection x)) om) YZ
  rw [hLHS, hRHS]
  exact (ccTensorBilinSymm_symm (I := I) g₀ P x u
    (PDE.DeTurck.connectionDifference (I := I) gA gB x (YZ 0) (YZ 1))).symm

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem riemannianFiberNormSq_iteratedCovGrad_bilinearConnectionDifferenceLoweredCoefficient (g₀ : SmoothRiemannianMetric I M)
    (P : SmoothCcTensor g₀ 0 2) (gA gB : SmoothRiemannianMetric I M)
    (Ψc : SmoothCcTensor g₀ 1 2)
    (hΨc : ∀ x : M, Ψc.toSection x = connectionDifferenceFib (I := I) gA gB x) (n : ℕ) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g₀ 0 (3 + n) x
        ((iteratedCovGrad (I := I) g₀ 0 3 n
          (bilinearConnectionDifferenceLoweredCoefficient (I := I) (M := M) g₀ P gA gB)).toSection x) =
      riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + n) x
        ((iteratedCovGrad (I := I) g₀ 1 2 n
          (ccOperatorFieldComp (I := I) (M := M) g₀ 1 1 2 Ψc
            (cometricRaiseSlot0Field (I := I) (M := M) g₀ 0
              (ccTensor02Symm (I := I) (M := M) g₀ P)))).toSection x) := by
  calc riemannianFiberNormSq (I := I) (M := M) g₀ 0 (3 + n) x
        ((iteratedCovGrad (I := I) g₀ 0 3 n
          (bilinearConnectionDifferenceLoweredCoefficient (I := I) (M := M) g₀ P gA gB)).toSection x)
      = riemannianFiberNormSq (I := I) (M := M) g₀ 0 (3 + n) x
          ((iteratedCovGrad (I := I) g₀ 0 3 n
            (domDomCongrSection (I := I) g₀ (finRotate 3)
              (bilinearConnectionDifferenceLoweredCoefficient (I := I) (M := M) g₀ P gA gB))).toSection x) :=
        (riemannianFiberNormSq_iteratedCovGrad_domDomCongrSection (I := I) (M := M) g₀
          (finRotate 3) (bilinearConnectionDifferenceLoweredCoefficient (I := I) (M := M) g₀ P gA gB) n x).symm
    _ = riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + n) x
          ((iteratedCovGrad (I := I) g₀ 1 2 n
            (cometricRaiseSlot0Field (I := I) (M := M) g₀ 1
              (domDomCongrSection (I := I) g₀ (finRotate 3)
                (bilinearConnectionDifferenceLoweredCoefficient (I := I) (M := M) g₀ P gA gB)))).toSection x) :=
        (riemannianFiberNormSq_iteratedCovGrad_cometricRaiseSlot0Field_eq (I := I) (M := M) g₀ 1
          (domDomCongrSection (I := I) g₀ (finRotate 3)
            (bilinearConnectionDifferenceLoweredCoefficient (I := I) (M := M) g₀ P gA gB)) n x).symm
    _ = riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + n) x
          ((iteratedCovGrad (I := I) g₀ 1 2 n
            (ccOperatorFieldComp (I := I) (M := M) g₀ 1 1 2 Ψc
              (cometricRaiseSlot0Field (I := I) (M := M) g₀ 0
                (ccTensor02Symm (I := I) (M := M) g₀ P)))).toSection x) := by
        rw [bilinearConnectionDifferenceLoweredCoefficient_raise_eq (I := I) (M := M) g₀ P gA gB Ψc hΨc]

omit [NeZero (Module.finrank ℝ E)] in
theorem normSq_iteratedCovGrad_metricLoweredConnectionDifferenceCoefficient (g₀ g₁ : SmoothRiemannianMetric I M) (n : ℕ) :
    ‖iteratedCovGrad (I := I) g₀ 0 3 n (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁)‖ ^ 2 =
      ‖iteratedCovGrad (I := I) g₀ 1 2 n (connectionDifferenceSection (I := I) g₁ g₀)‖ ^ 2 := by
  rw [lieFirstOrder_normSq_eq_integral, lieFirstOrder_normSq_eq_integral]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  exact metricLoweredConnectionDifferenceCoefficient_fiber_norm_sq_eq (I := I) (M := M) g₀ g₁ n x

omit [NeZero (Module.finrank ℝ E)] in
theorem normSq_iteratedCovGrad_bilinearConnectionDifferenceLoweredCoefficient (g₀ : SmoothRiemannianMetric I M)
    (P : SmoothCcTensor g₀ 0 2) (gA gB : SmoothRiemannianMetric I M)
    (Ψc : SmoothCcTensor g₀ 1 2)
    (hΨc : ∀ x : M, Ψc.toSection x = connectionDifferenceFib (I := I) gA gB x) (n : ℕ) :
    ‖iteratedCovGrad (I := I) g₀ 0 3 n (bilinearConnectionDifferenceLoweredCoefficient (I := I) (M := M) g₀ P gA gB)‖ ^ 2 =
      ‖iteratedCovGrad (I := I) g₀ 1 2 n
        (ccOperatorFieldComp (I := I) (M := M) g₀ 1 1 2 Ψc
          (cometricRaiseSlot0Field (I := I) (M := M) g₀ 0
            (ccTensor02Symm (I := I) (M := M) g₀ P)))‖ ^ 2 := by
  rw [lieFirstOrder_normSq_eq_integral, lieFirstOrder_normSq_eq_integral]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  exact riemannianFiberNormSq_iteratedCovGrad_bilinearConnectionDifferenceLoweredCoefficient (I := I) (M := M) g₀ P gA gB Ψc hΨc n x

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem riemannianFiberNormSq_iteratedCovGrad_cometricRaise_domDomCongrSection (g₀ : SmoothRiemannianMetric I M)
    (σ : Equiv.Perm (Fin 3)) (κ' : SmoothCcTensor g₀ 0 3) (n : ℕ) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + n) x
        ((iteratedCovGrad (I := I) g₀ 1 2 n
          (cometricRaiseSlot0Field (I := I) (M := M) g₀ 1
            (domDomCongrSection (I := I) g₀ σ κ'))).toSection x) =
      riemannianFiberNormSq (I := I) (M := M) g₀ 0 (3 + n) x
        ((iteratedCovGrad (I := I) g₀ 0 3 n κ').toSection x) := by
  rw [riemannianFiberNormSq_iteratedCovGrad_cometricRaiseSlot0Field_eq (I := I) (M := M) g₀ 1
    (domDomCongrSection (I := I) g₀ σ κ') n x]
  exact riemannianFiberNormSq_iteratedCovGrad_domDomCongrSection (I := I) (M := M) g₀
    σ κ' n x

omit [NeZero (Module.finrank ℝ E)] in
theorem normSq_iteratedCovGrad_cometricRaise_domDomCongrSection (g₀ : SmoothRiemannianMetric I M)
    (σ : Equiv.Perm (Fin 3)) (κ' : SmoothCcTensor g₀ 0 3) (n : ℕ) :
    ‖iteratedCovGrad (I := I) g₀ 1 2 n
        (cometricRaiseSlot0Field (I := I) (M := M) g₀ 1
          (domDomCongrSection (I := I) g₀ σ κ'))‖ ^ 2 =
      ‖iteratedCovGrad (I := I) g₀ 0 3 n κ'‖ ^ 2 := by
  rw [lieFirstOrder_normSq_eq_integral, lieFirstOrder_normSq_eq_integral]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  exact riemannianFiberNormSq_iteratedCovGrad_cometricRaise_domDomCongrSection (I := I) (M := M) g₀ σ κ' n x

omit [NeZero (Module.finrank ℝ E)] in
theorem normSq_iteratedCovGrad_deTurckLieFirstOrderBackgroundLoweredConnectionDifference (g₀ g₁ g_bg : SmoothRiemannianMetric I M)
    (q : ℕ) :
    ‖iteratedCovGrad g₀ 0 3 q
        (deTurckLieFirstOrderBackgroundLoweredConnectionDifference g₀ g₁ g_bg)‖ ^ 2 =
      ‖iteratedCovGrad g₀ 0 3 q (metricConnectionDifferenceLoweredCoefficient g₀ g₁ g_bg)‖ ^ 2 := by
  rw [metricConnectionDifferenceLoweredCoefficient_eq_neg_kappa, iteratedCovGrad_neg, norm_neg]

omit [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem riemannianFiberNormSq_deTurckLieFirstOrderBackgroundLoweredConnectionDifference (g₀ g₁ g_bg : SmoothRiemannianMetric I M) (x : M) :
    riemannianFiberNormSq g₀ 0 3 x
        ((deTurckLieFirstOrderBackgroundLoweredConnectionDifference g₀ g₁ g_bg).toSection x) =
      riemannianFiberNormSq g₀ 0 3 x
        ((metricConnectionDifferenceLoweredCoefficient g₀ g₁ g_bg).toSection x) := by
  rw [metricConnectionDifferenceLoweredCoefficient_eq_neg_kappa, SmoothCcTensor.toSection_neg,
    ContMDiffSection.coe_neg, Pi.neg_apply, DifferentialGeometry.TensorMetric.riemannianFiberNormSq_neg]

omit [NeZero (Module.finrank ℝ E)] in
/-- The background term and the first-order term contribute additively. -/
theorem covariantJetNormSq_metricConnectionDifferenceLoweredCoefficient_le_sq
    (g₀ g₁ gB : SmoothRiemannianMetric I M) (m : ℕ) (P : SmoothCcTensor g₀ 0 2)
    (htie : ∀ (y : M) (v w : TangentSpace I y),
      g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm g₀ P y v w)
    {A F B : ℝ} (hA : 0 ≤ A) (hF : 0 ≤ F) (hB : 0 ≤ B)
    (hP : covariantJetNormSq g₀ (m + 1) P ≤ A ^ 2)
    (hFix : covariantJetNormSq g₀ m (metricLoweredConnectionDifferenceCoefficient g₀ gB) ≤ F ^ 2)
    (hPb : covariantJetNormSq g₀ m (bilinearConnectionDifferenceLoweredCoefficient g₀ P g₀ gB) ≤ B ^ 2) :
    covariantJetNormSq g₀ m (metricConnectionDifferenceLoweredCoefficient g₀ g₁ gB) ≤
      (A + F + B) ^ 2 := by
  rw [metricConnectionDifferenceLoweredCoefficient_decomp g₀ g₁ gB P htie]
  exact covariantJetNormSq_add_le_sq g₀ (add_nonneg hA hF) hB
    (covariantJetNormSq_sub_le_sq g₀ hA hF
      ((covariantJetNormSq_metricConnectionDifferenceLoweredCoefficient_self_le
        g₀ g₁ m P htie).trans hP) hFix) hPb

/-- Relative to an arbitrary fixed background, the lowered connection difference
is affine in the perturbation and its first derivative.  The bound holds at every
order with no smallness or Sobolev regularity assumption on the perturbation. -/
theorem metricConnectionDifferenceLoweredCoefficient_jetL2_tame
    (g₀ gB : SmoothRiemannianMetric I M) (δ₀ : ℝ) :
    ∃ F : ℕ → ℝ, (∀ i, 0 ≤ F i) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm g₀ P y v w)
        {δ : ℝ}, δ ≤ δ₀ → 0 ≤ δ →
        metricCauchySchwarzBound g₀ (ccTensorBilinSymm g₀ P) δ →
        ∀ l, covariantJetNormSq g₀ l (metricConnectionDifferenceLoweredCoefficient g₀ g₁ gB) ≤
          F l * (1 + covariantJetNormSq g₀ (l + 1) P) := by
  let D := deTurckLieFirstOrderBackgroundConnectionDifference g₀ g₀ gB
  let B := metricLoweredConnectionDifferenceCoefficient g₀ gB
  obtain ⟨Λ, hΛ, hD⟩ := exists_bound_riemannianFiberNormSq_smoothCcTensor g₀ 1 2 D
  obtain ⟨C, hC, hc⟩ := exists_operatorFieldComposition_l2_tame g₀ 1 1 2
  let L : ℝ := (Module.finrank ℝ E : ℝ) * δ₀ ^ 2
  have hL : 0 ≤ L := by unfold L; positivity
  let F (l : ℕ) := ∑ q ∈ Finset.range (l + 1), diagonalGridGrowthFactor (E := E) q *
      (C q * (L * covariantJetNormSq g₀ q D + Λ * 1))
  have hF (l : ℕ) : 0 ≤ F l := Finset.sum_nonneg fun q _ =>
    mul_nonneg (diagonalGridGrowthFactor_nonneg (E := E) q) (mul_nonneg (hC q)
      (add_nonneg (mul_nonneg hL (covariantJetNormSq_nonneg g₀ (m := q) D)) (by positivity)))
  refine ⟨fun l => 3 * (1 + covariantJetNormSq g₀ l B + F l),
    fun l => by have := covariantJetNormSq_nonneg g₀ (m := l) B; have := hF l; positivity, ?_⟩
  intro g₁ P htie δ hδ_le hδ0 hδ l
  let W := 1 + covariantJetNormSq g₀ (l + 1) P
  have hW : 1 ≤ W := le_add_of_nonneg_right (covariantJetNormSq_nonneg _ _)
  let S := cometricRaiseSlot0Field g₀ 0 (ccTensor02Symm g₀ P)
  have hS (x : M) : riemannianFiberNormSq g₀ 1 1 x (S.toSection x) ≤ L := by
    have e := riemannianFiberNormSq_iteratedCovGrad_cometricRaiseSlot0Field_eq g₀ 0
      (ccTensor02Symm g₀ P) 0 x
    simp only [iteratedCovGrad_zero] at e
    exact e.le.trans ((riemannianFiberNormSq_tensorSymmetrization_le_finrank_mul_sq g₀ P hδ x).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ0 hδ_le 2) (by positivity)))
  have hSjet (q : ℕ) (hq : q ≤ l) : covariantJetNormSq g₀ q S ≤ 1 * W := by
    rw [one_mul]
    refine le_trans ?_ ((covariantJetNormSq_mono g₀ (by omega : q ≤ l + 1) P).trans
      (le_add_of_nonneg_left zero_le_one))
    unfold covariantJetNormSq S
    refine Finset.sum_le_sum fun i _ => ?_
    rw [lieFirstOrder_normSq_iteratedCovGrad_raise_eq]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_iteratedCovGrad_tensorSymmetrization_le g₀ P i) 2
  let K := metricConnectionDifferenceLoweredCoefficient g₀ g₁ g₀
  let A := bilinearConnectionDifferenceLoweredCoefficient g₀ P g₀ gB
  have hA : covariantJetNormSq g₀ l A ≤ F l * W := by
    refine le_trans ?_ (OperatorFieldCompositionJetBound.sum_mul_le g₀ 1 1 2 l W D S C hc
      Λ L (fun q => covariantJetNormSq g₀ q D) (fun _ => 1) hΛ hL hD hS
      (fun q _ => le_mul_of_one_le_right (covariantJetNormSq_nonneg g₀ (m := q) D) hW) hSjet)
    exact (Finset.sum_congr rfl fun q _ =>
      normSq_iteratedCovGrad_bilinearConnectionDifferenceLoweredCoefficient g₀ P g₀ gB D
        (fun _ => rfl) q).le
  have hK : covariantJetNormSq g₀ l K ≤ W :=
    (covariantJetNormSq_metricConnectionDifferenceLoweredCoefficient_self_le g₀ g₁ l P htie).trans
      (le_add_of_nonneg_left zero_le_one)
  have hB := le_mul_of_one_le_right (covariantJetNormSq_nonneg g₀ (m := l) B) hW
  rw [metricConnectionDifferenceLoweredCoefficient_decomp g₀ g₁ gB P htie]
  have hsum : covariantJetNormSq g₀ l (K - B + A) ≤
      3 * (covariantJetNormSq g₀ l K + covariantJetNormSq g₀ l B + covariantJetNormSq g₀ l A) := by
    simpa [Fin.sum_univ_succ, add_assoc, sub_eq_add_neg, covariantJetNormSq_neg] using
      covariantJetNormSq_sum_le_card_mul_sum g₀ l Finset.univ ![K, -B, A]
  refine hsum.trans ?_
  change _ ≤ 3 * (1 + covariantJetNormSq g₀ l B + F l) * W
  rw [mul_assoc 3 _ W, add_mul, add_mul, one_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add hK hB) hA) (by norm_num)

theorem metricConnectionDifferenceLoweredCoefficient_jetL2_ballUniform
    (g₀ g_bg : SmoothRiemannianMetric I M) (a : ℕ)
    (ha : 4 * (Module.finrank ℝ E / 2 + 1) ≤ a) (R δ₀ : ℝ) :
    ∃ (Λ : ℝ) (F : ℕ → ℝ), 0 ≤ Λ ∧ (∀ i, 0 ≤ F i) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hδ : gFibreOpBound g₀
          (ccTensorBilinSymm g₀ P) δ),
        (∀ j : ℕ, j ≤ a + 2 → ‖iteratedCovGrad g₀ 0 2 j P‖ ≤ R) →
        (∀ x : M, riemannianFiberNormSq g₀ 0 3 x
            ((metricConnectionDifferenceLoweredCoefficient g₀ g₁ g_bg).toSection x) ≤ Λ) ∧
        (∀ i : ℕ, i ≤ a →
          ∑ q ∈ Finset.range (i + 1),
            ‖iteratedCovGrad g₀ 0 3 q
              (metricConnectionDifferenceLoweredCoefficient g₀ g₁ g_bg)‖ ^ 2 ≤ F i) := by
  obtain ⟨F, hF, ht⟩ := metricConnectionDifferenceLoweredCoefficient_jetL2_tame g₀ g_bg δ₀
  obtain ⟨C, _, hC⟩ := exists_sum_fiberNormSq_iteratedCovGrad_le_l2Jet_sq g₀ 0 3 0 a (by omega)
  let G (i : ℕ) : ℝ := F i * (1 + ((i + 2 : ℕ) : ℝ) * R ^ 2)
  have hG (i : ℕ) : 0 ≤ G i := mul_nonneg (hF i) (by positivity)
  refine ⟨C ^ 2 * G a, G, mul_nonneg (sq_nonneg _) (hG a), hG, ?_⟩
  intro g₁ P htie δ hδ_le hδ0 hδ hPball
  let K := metricConnectionDifferenceLoweredCoefficient g₀ g₁ g_bg
  have hK (i : ℕ) (hi : i ≤ a) : covariantJetNormSq g₀ i K ≤ G i := by
    refine (ht g₁ P htie hδ_le hδ0 hδ i).trans
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (hF i))
    unfold covariantJetNormSq
    simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using
      Finset.sum_le_sum (s := Finset.range (i + 2)) fun j hj => pow_le_pow_left₀ (norm_nonneg _)
        (hPball j (by have := Finset.mem_range.mp hj; omega)) 2
  refine ⟨fun x => ?_, hK⟩
  have h := hC K x
  simp only [zero_add, Finset.sum_range_one, iteratedCovGrad_zero] at h
  exact h.trans (mul_le_mul_of_nonneg_left (hK a le_rfl) (sq_nonneg C))

theorem lieFirstOrder_backgroundCoefficient_bounds (g₀ g_bg : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ (Λ : ℝ) (F : ℕ → ℝ), 0 ≤ Λ ∧ (∀ i, 0 ≤ F i) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hδ : metricCauchySchwarzBound g₀ (ccTensorBilinSymm g₀ P) δ),
        (∀ j : ℕ, j ≤ a + 2 → ‖iteratedCovGrad g₀ 0 2 j P‖ ≤ R) →
        (∀ x : M, riemannianFiberNormSq g₀ 1 2 x
            ((deTurckLieFirstOrderBackgroundCoefficient g₀ g₁ g_bg).toSection x) ≤ Λ) ∧
        (∀ i : ℕ, i ≤ a →
          ∑ q ∈ Finset.range (i + 1),
            ‖iteratedCovGrad g₀ 1 2 q
              (deTurckLieFirstOrderBackgroundCoefficient g₀ g₁ g_bg)‖ ^ 2 ≤ F i) := by
  classical
  obtain ⟨Λκ, Fκ, hΛκ_nn, hFκ_nn, hκ⟩ :=
    metricConnectionDifferenceLoweredCoefficient_jetL2_ballUniform g₀ g_bg a (by omega) R δ₀
  obtain ⟨Λsf, Fsf, hΛsf_nn, hFsf_nn, hsf⟩ :=
    lieFirstOrder_sharpFlat_bounds g₀ a ha_super hR hδ₀
  obtain ⟨C2b, hC2b_nn, hC2b⟩ := exists_operatorFieldComposition_l2_tame g₀ 1 1 2
  refine ⟨Λκ * Λsf,
    fun i => ∑ q ∈ Finset.range (i + 1),
      diagonalGridGrowthFactor (E := E) q * (C2b q * (Λsf * Fκ q + Λκ * Fsf q)),
    mul_nonneg hΛκ_nn hΛsf_nn,
    fun i => Finset.sum_nonneg fun q _ => mul_nonneg (diagonalGridGrowthFactor_nonneg (E := E) q)
      (mul_nonneg (hC2b_nn q) (add_nonneg (mul_nonneg hΛsf_nn (hFκ_nn q))
        (mul_nonneg hΛκ_nn (hFsf_nn q)))), ?_⟩
  intro g₁ P htie δ hδ_le hδ0 hδ hPball
  obtain ⟨hκ0, hκL2⟩ := hκ g₁ P htie hδ_le hδ0 hδ hPball
  obtain ⟨hsf0, hsfL2⟩ := hsf g₁ P htie hδ_le hδ0 hδ hPball
  let U := deTurckLieFirstOrderBackgroundLoweredConnectionDifference g₀ g₁ g_bg
  let V := cometricRaiseSlot0Field g₀ 1 (domDomCongrSection g₀ lieFirstOrderRhoSlot0 U)
  have hV (x : M) : riemannianFiberNormSq g₀ 1 2 x (V.toSection x) ≤ Λκ := by
    have h := riemannianFiberNormSq_iteratedCovGrad_cometricRaise_domDomCongrSection g₀
      lieFirstOrderRhoSlot0 U 0 x
    simp only [iteratedCovGrad_zero] at h
    exact h.le.trans ((riemannianFiberNormSq_deTurckLieFirstOrderBackgroundLoweredConnectionDifference
      g₀ g₁ g_bg x).le.trans (hκ0 x))
  refine OperatorFieldCompositionJetBound.sum_le g₀ 1 1 2 a V (sharpFlatEndoCc g₀ g₁) C2b hC2b
    Λκ Λsf Fκ Fsf hΛκ_nn hΛsf_nn hV hsf0 ?_ hsfL2
  intro i hi
  refine le_trans ?_ (hκL2 i hi)
  exact (Finset.sum_congr rfl fun n _ =>
    (normSq_iteratedCovGrad_cometricRaise_domDomCongrSection g₀ lieFirstOrderRhoSlot0 U n).trans
    (normSq_iteratedCovGrad_deTurckLieFirstOrderBackgroundLoweredConnectionDifference g₀ g₁ g_bg n)).le

end DifferentialGeometry.Analysis.Sobolev
