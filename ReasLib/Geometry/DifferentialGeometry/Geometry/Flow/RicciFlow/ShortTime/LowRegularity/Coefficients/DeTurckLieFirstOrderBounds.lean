/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Coefficients.JetBounds
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.TensorHilbert.DeTurckLie.FirstOrderTerm.L2JetBound
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.TensorHilbert.DeTurckVectorField.EndomorphismInsertion.Bounds
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.TensorHilbert.DeTurckLie.FirstOrderTerm.BackgroundCoefficientBounds
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.TensorHilbert.LieCorrection.ZeroOrder.MixedConnectionExpansion
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Uniform.Application.MixedTensorSecondOrderBounds
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Uniform.Coefficients.SecondOrderBounds
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Uniform.Application.FixedConnectionSecondOrderBounds

open DifferentialGeometry.TensorMetric
  (riemannianFiberNormSq riemannianFiberNormSq_nonneg)

open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold MeasureTheory Set DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry.PDE.RicciFlow

open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure

open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.PDE.DeTurck.RicciLinearization

variable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

open DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M]
    [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
private theorem low_grid_nonneg
    (g : SmoothRiemannianMetric I M) (P : SmoothCcTensor g 0 2)
    (k : ℕ) (x : M) :
    0 ≤ lowJetGrid (I := I) (M := M) g P k x := by
  unfold lowJetGrid
  exact Finset.sum_nonneg fun n _ => Finset.sum_nonneg fun e _ =>
    Finset.prod_nonneg fun m _ =>
      riemannianFiberNormSq_nonneg (I := I) (M := M) g
        0 (2 + e m) x _

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] in
private theorem fix_eq_neg
    (g₀ gB : SmoothRiemannianMetric I M) :
    deTurckLieFirstOrderBackgroundConnectionDifference g₀ g₀ gB =
      -(connectionDifferenceSection (I := I) gB g₀) := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  rw [SmoothCcTensor.toSection_neg, ContMDiffSection.coe_neg, Pi.neg_apply]
  change connectionDifferenceFib (I := I) g₀ gB x =
    -(connectionDifferenceFib (I := I) gB g₀ x)
  apply tensorRSSpace_ext 1 2 x
  intro om
  apply ContinuousMultilinearMap.ext
  intro YZ
  change Tensor0SSpace.eval
      ((connectionDifferenceFib (I := I) g₀ gB x) om) YZ =
    Tensor0SSpace.eval
      ((-(connectionDifferenceFib (I := I) gB g₀ x) : TensorRSSpace 1 2 I x) om) YZ
  rw [Tensor0SSpace.eval_eq]
  rw [connectionDifferenceFib_apply_eval]
  rw [show (-(connectionDifferenceFib (I := I) gB g₀ x) : TensorRSSpace 1 2 I x) om =
      -((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 2 I x from
        connectionDifferenceFib (I := I) gB g₀ x) om) from rfl,
    Tensor0SSpace.eval_neg, Tensor0SSpace.eval_eq, connectionDifferenceFib_apply_eval,
    PDE.DeTurck.connectionDifference_antisymm g₀ gB x (YZ 0) (YZ 1)]
  rw [← cotangentToDual_apply (I := I) om
      (-PDE.DeTurck.connectionDifference (I := I) gB g₀ x (YZ 0) (YZ 1)),
    ← cotangentToDual_apply (I := I) om
      (PDE.DeTurck.connectionDifference (I := I) gB g₀ x (YZ 0) (YZ 1)),
    map_neg]

theorem lieFix_h2_uniform
    (hDim : Module.finrank ℝ E = 3)
    (gBase : SmoothRiemannianMetric I M) {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ∃ F : ℝ, 0 ≤ F ∧
      ∀ g₀ : SmoothRiemannianMetric I M,
        MetricUniformEquivalentOn (I := I) Set.univ gBase g₀ Λ →
        MetricCovDerivOrderBoundOn (I := I) Set.univ 1 g₀ gBase Λ →
        MetricCovDerivOrderBoundOn (I := I) Set.univ 2 g₀ gBase Λ →
        MetricCovDerivOrderBoundOn (I := I) Set.univ 3 g₀ gBase Λ →
        (∑ j ∈ Finset.range 3,
          ‖iteratedCovGrad (I := I) g₀ 1 2 j
            (deTurckLieFirstOrderBackgroundConnectionDifference g₀ g₀ gBase)‖ ^ 2) ≤ F ^ 2 := by
  obtain ⟨F, hF, hfix⟩ :=
    connFix_h2_uniform (E := E) (H := H) (I := I) (M := M) hDim gBase hΛ
  refine ⟨F, hF, ?_⟩
  intro g₀ hEq hjet1 hjet2 hjet3
  rw [fix_eq_neg (I := I) (M := M) g₀ gBase]
  simpa only [iteratedCovGrad_neg, norm_neg] using
    hfix g₀ hEq hjet1 hjet2 hjet3

theorem pbLow_h2_uniform
    (hDim : Module.finrank ℝ E = 3)
    (gBase : SmoothRiemannianMetric I M) {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ∃ B : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B R) ∧
      ∀ g₀ : SmoothRiemannianMetric I M,
        MetricUniformEquivalentOn (I := I) Set.univ gBase g₀ Λ →
        MetricCovDerivOrderBoundOn (I := I) Set.univ 1 g₀ gBase Λ →
        MetricCovDerivOrderBoundOn (I := I) Set.univ 2 g₀ gBase Λ →
        MetricCovDerivOrderBoundOn (I := I) Set.univ 3 g₀ gBase Λ →
        ∀ (P : SmoothCcTensor g₀ 0 2) (R : ℝ), 0 ≤ R →
        (∑ j ∈ Finset.range 3,
          ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) ≤ R ^ 2 →
        (∑ i ∈ Finset.range 3,
          ‖iteratedCovGrad (I := I) g₀ 0 3 i
            (bilinearConnectionDifferenceLoweredCoefficient (I := I) (M := M) g₀ P g₀ gBase)‖ ^ 2) ≤
          (B R) ^ 2 := by
  classical
  obtain ⟨C, hC, hprod⟩ :=
    operatorFieldComposition_h2_h2_to_h2_uniform_bound (E := E) (H := H) (I := I) (M := M) hDim gBase hΛ 1 1 2
  obtain ⟨F, hF, hfix⟩ :=
    lieFix_h2_uniform (I := I) (M := M) hDim gBase hΛ
  let B : ℝ → ℝ := fun R => C * F * R
  refine ⟨B, fun R hR => mul_nonneg (mul_nonneg hC hF) hR, ?_⟩
  intro g₀ hEq hjet1 hjet2 hjet3 P R hR hP
  let W : SmoothCcTensor g₀ 1 1 :=
    cometricRaiseSlot0Field (I := I) (M := M) g₀ 0
      (ccTensor02Symm (I := I) (M := M) g₀ P)
  have hWterm : ∀ j ∈ Finset.range 3,
      ‖iteratedCovGrad (I := I) g₀ 1 1 j W‖ ^ 2 ≤
        ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2 := by
    intro j hj
    have hraise :
        ‖iteratedCovGrad (I := I) g₀ 1 1 j W‖ ^ 2 =
          ‖iteratedCovGrad (I := I) g₀ 0 2 j
            (ccTensor02Symm (I := I) (M := M) g₀ P)‖ ^ 2 := by
      rw [SmoothCcTensor.norm_def, SmoothCcTensor.norm_def,
        tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs,
        tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs]
      exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => by
        simpa only [W] using
          (riemannianFiberNormSq_iteratedCovGrad_cometricRaiseSlot0Field_eq
            (I := I) (M := M) g₀ 0
            (ccTensor02Symm (I := I) (M := M) g₀ P) j x))
    rw [hraise]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_iteratedCovGrad_tensorSymmetrization_le g₀ P j) 2
  have hW : (∑ j ∈ Finset.range 3,
      ‖iteratedCovGrad (I := I) g₀ 1 1 j W‖ ^ 2) ≤ R ^ 2 :=
    (Finset.sum_le_sum hWterm).trans hP
  have hFix : (∑ j ∈ Finset.range 3,
      ‖iteratedCovGrad (I := I) g₀ 1 2 j
        (deTurckLieFirstOrderBackgroundConnectionDifference g₀ g₀ gBase)‖ ^ 2) ≤ F ^ 2 := by
    exact hfix g₀ hEq hjet1 hjet2 hjet3
  have hout := hprod g₀ hEq hjet1 hjet2
    (deTurckLieFirstOrderBackgroundConnectionDifference g₀ g₀ gBase) W F R
    hF hR hFix hW
  have heq : (∑ i ∈ Finset.range 3,
      ‖iteratedCovGrad (I := I) g₀ 0 3 i
        (bilinearConnectionDifferenceLoweredCoefficient (I := I) (M := M) g₀ P g₀ gBase)‖ ^ 2) =
      ∑ i ∈ Finset.range 3,
        ‖iteratedCovGrad (I := I) g₀ 1 2 i
          (ccOperatorFieldComp (I := I) (M := M) g₀ 1 1 2
            (deTurckLieFirstOrderBackgroundConnectionDifference g₀ g₀ gBase) W)‖ ^ 2 := by
    exact Finset.sum_congr rfl fun i _ =>
      normSq_iteratedCovGrad_bilinearConnectionDifferenceLoweredCoefficient g₀ P g₀ gBase
        (deTurckLieFirstOrderBackgroundConnectionDifference g₀ g₀ gBase) (fun _ => rfl) i
  rw [heq]
  simpa only [B] using hout

theorem kappaBackground_h1_uniform
    (hDim : Module.finrank ℝ E = 3)
    (gBase : SmoothRiemannianMetric I M) {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ∃ B : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B R) ∧
      ∀ g₀ : SmoothRiemannianMetric I M,
        MetricUniformEquivalentOn (I := I) Set.univ gBase g₀ Λ →
        MetricCovDerivOrderBoundOn (I := I) Set.univ 1 g₀ gBase Λ →
        MetricCovDerivOrderBoundOn (I := I) Set.univ 2 g₀ gBase Λ →
        MetricCovDerivOrderBoundOn (I := I) Set.univ 3 g₀ gBase Λ →
        ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2),
          (∀ (y : M) (v w : TangentSpace I y),
            g₁.inner y v w = g₀.inner y v w +
              ccTensorBilinSymm (I := I) g₀ P y v w) →
          ∀ R : ℝ, 0 ≤ R →
          (∑ j ∈ Finset.range 3,
            ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) ≤ R ^ 2 →
          (∑ i ∈ Finset.range 2,
            ‖iteratedCovGrad (I := I) g₀ 0 3 i
              (metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g₀ g₁ gBase)‖ ^ 2) ≤
            (B R) ^ 2 := by
  obtain ⟨BP, hBP_nn, hBP⟩ :=
    pbLow_h2_uniform (I := I) (M := M) hDim gBase hΛ
  obtain ⟨F, hF, hfix⟩ :=
    connFix_h2_uniform (E := E) (H := H) (I := I) (M := M) hDim gBase hΛ
  refine ⟨fun R => R + F + BP R, fun R hR => add_nonneg (add_nonneg hR hF) (hBP_nn R hR), ?_⟩
  intro g₀ hEq hjet1 hjet2 hjet3 g₁ P htie R hR hP
  have hFix : covariantJetNormSq g₀ 2 (metricLoweredConnectionDifferenceCoefficient g₀ gBase) ≤ F ^ 2 :=
    (Finset.sum_congr rfl fun i _ =>
      normSq_iteratedCovGrad_metricLoweredConnectionDifferenceCoefficient g₀ gBase i).le.trans
      (hfix g₀ hEq hjet1 hjet2 hjet3)
  exact covariantJetNormSq_metricConnectionDifferenceLoweredCoefficient_le_sq
    g₀ g₁ gBase 1 P htie hR hF (hBP_nn R hR) hP
    ((covariantJetNormSq_mono g₀ (by decide : 1 ≤ 2) _).trans hFix)
    ((covariantJetNormSq_mono g₀ (by decide : 1 ≤ 2) _).trans
      (hBP g₀ hEq hjet1 hjet2 hjet3 P R hR hP))

private theorem exists_sharpFlatEndoCc_covariantJetNormSq_two_bound
    (hDim : Module.finrank ℝ E = 3)
    (g₀ : SmoothRiemannianMetric I M) {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ B : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B R) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w +
            ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ_nonneg : 0 ≤ δ)
        (_hbound : metricCauchySchwarzBound (I := I) (M := M) g₀
          (ccTensorBilinSymm (I := I) g₀ P) δ)
        (R : ℝ), 0 ≤ R →
        covariantJetNormSq g₀ 2 P ≤ R ^ 2 →
        covariantJetNormSq g₀ 2
          (sharpFlatEndoCc (I := I) g₀ g₁) ≤ (B R) ^ 2 := by
  classical
  obtain ⟨C, hC, hgrid⟩ :=
    exists_metricComparisonDifferenceEndomorphismField_covariant_jet_bound
      (I := I) (M := M) g₀ hδ₀
  obtain ⟨BD, hBD, hdiff⟩ :=
    h2_of_grid_low (I := I) (M := M) (r := 1) (s := 1)
      hDim g₀ C hC
  let Fix : SmoothCcTensor g₀ 1 1 :=
    slotInsertEndoCc (I := I) (M := M) g₀ 0
      (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₀)
  let QF : ℝ := covariantJetNormSq g₀ 2 Fix
  have hQF : 0 ≤ QF := Finset.sum_nonneg fun i _ => sq_nonneg _
  let AF : ℝ := Real.sqrt QF
  have hAF : 0 ≤ AF := Real.sqrt_nonneg _
  have hFix : covariantJetNormSq g₀ 2 Fix ≤ AF ^ 2 := by
    change QF ≤ AF ^ 2
    rw [show AF ^ 2 = QF by simp only [AF, Real.sq_sqrt hQF]]
  let B : ℝ → ℝ := fun R => BD R + AF
  refine ⟨B, fun R hR => add_nonneg (hBD R hR) hAF, ?_⟩
  intro g₁ P htie δ hδ_le hδ_nonneg hbound R hR hP
  let Diff : SmoothCcTensor g₀ 1 1 :=
    slotInsertEndoCc (I := I) (M := M) g₀ 0
      (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁)
  have hDiff : covariantJetNormSq g₀ 2 Diff ≤
      (BD R) ^ 2 := by
    refine hdiff P Diff R hR hP ?_
    intro i hi x
    have hraw := hgrid g₁ P htie hδ_le hδ_nonneg hbound i x
    have himem : i ∈ Finset.range (i + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_self i)
    have hsingle : lowJetGrid (I := I) (M := M) g₀ P i x ≤
        ∑ k ∈ Finset.range (i + 1),
          lowJetGrid (I := I) (M := M) g₀ P k x :=
      Finset.single_le_sum
        (f := fun k => lowJetGrid (I := I) (M := M) g₀ P k x)
        (fun k _ => low_grid_nonneg (I := I) (M := M) g₀ P k x) himem
    exact hraw.trans (mul_le_mul_of_nonneg_left hsingle (hC i))
  rw [sharpFlatEndoCc_eq_sum_slotInsert]
  exact covariantJetNormSq_add_le_sq g₀ (hBD R hR) hAF hDiff hFix

omit [NeZero (Module.finrank ℝ E)] in
private theorem lieFirstOrderBackgroundCoefficient_le
    (g₀ g₁ gB : SmoothRiemannianMetric I M) (m : ℕ) (P : SmoothCcTensor g₀ 0 2)
    (htie : ∀ (y : M) (v w : TangentSpace I y),
      g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm g₀ P y v w)
    {C A F B S : ℝ} (hA : 0 ≤ A) (hF : 0 ≤ F) (hB : 0 ≤ B) (hS : 0 ≤ S)
    (hP : covariantJetNormSq g₀ (m + 1) P ≤ A ^ 2)
    (hFix : covariantJetNormSq g₀ m (metricLoweredConnectionDifferenceCoefficient g₀ gB) ≤ F ^ 2)
    (hPb : covariantJetNormSq g₀ m (bilinearConnectionDifferenceLoweredCoefficient g₀ P g₀ gB) ≤ B ^ 2)
    (hSharp : covariantJetNormSq g₀ m (sharpFlatEndoCc g₀ g₁) ≤ S ^ 2)
    (happ : ∀ (X : SmoothCcTensor g₀ 1 2) (Y : SmoothCcTensor g₀ 1 1) (a b : ℝ),
      0 ≤ a → 0 ≤ b → covariantJetNormSq g₀ m X ≤ a ^ 2 →
      covariantJetNormSq g₀ m Y ≤ b ^ 2 →
      covariantJetNormSq g₀ m (ccOperatorFieldComp g₀ 1 1 2 X Y) ≤ (C * a * b) ^ 2) :
    covariantJetNormSq g₀ m (deTurckLieFirstOrderBackgroundCoefficient g₀ g₁ gB) ≤
      (C * (F + B) * S + C * S * A) ^ 2 := by
  have hκ := covariantJetNormSq_metricConnectionDifferenceLoweredCoefficient_le_sq
    g₀ g₁ gB m P htie hA hF hB hP hFix hPb
  let R := cometricRaiseSlot0Field g₀ 1 (domDomCongrSection g₀ lieFirstOrderRhoSlot0
    (deTurckLieFirstOrderBackgroundLoweredConnectionDifference g₀ g₁ gB))
  have hR : covariantJetNormSq g₀ m R ≤ (A + F + B) ^ 2 := by
    unfold R
    rw [covariantJetNormSq_cometricRaiseSlot0Field, covariantJetNormSq_domDomCongrSection]
    rwa [metricConnectionDifferenceLoweredCoefficient_eq_neg_kappa, covariantJetNormSq_neg] at hκ
  refine (happ R _ _ _ (add_nonneg (add_nonneg hA hF) hB) hS hR hSharp).trans_eq ?_
  ring

private theorem psi_h2_tame
    (hDim : Module.finrank ℝ E = 3)
    (g₀ gB : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ B0 B1 : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B0 R) ∧
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B1 R) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w +
            ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ_nonneg : 0 ≤ δ)
        (_hbound : metricCauchySchwarzBound (I := I) (M := M) g₀
          (ccTensorBilinSymm (I := I) g₀ P) δ)
        (R A : ℝ), 0 ≤ R → 0 ≤ A →
        covariantJetNormSq g₀ 2 P ≤ R ^ 2 →
        covariantJetNormSq g₀ 3 P ≤ A ^ 2 →
        covariantJetNormSq g₀ 2
          (deTurckLieFirstOrderBackgroundCoefficient (I := I) (M := M) g₀ g₁ gB) ≤
            (B0 R + B1 R * A) ^ 2 := by
  classical
  obtain ⟨BP, hBP, hpb⟩ :=
    pbLow_h2 (I := I) (M := M) hDim g₀ gB
  obtain ⟨BS, hBS, hsharp⟩ :=
    exists_sharpFlatEndoCc_covariantJetNormSq_two_bound (I := I) (M := M) hDim g₀ hδ₀
  obtain ⟨C, hC, happ⟩ :=
    operator_field_composition_h2_h2_to_h2_bound (I := I) (M := M) hDim g₀ 1 1 2
  let Fix : SmoothCcTensor g₀ 0 3 :=
    metricLoweredConnectionDifferenceCoefficient (I := I) g₀ gB
  let QF : ℝ := covariantJetNormSq g₀ 2 Fix
  have hQF : 0 ≤ QF := Finset.sum_nonneg fun i _ => sq_nonneg _
  let AF : ℝ := Real.sqrt QF
  have hAF : 0 ≤ AF := Real.sqrt_nonneg _
  have hFix : covariantJetNormSq g₀ 2 Fix ≤ AF ^ 2 := by
    change QF ≤ AF ^ 2
    rw [show AF ^ 2 = QF by simp only [AF, Real.sq_sqrt hQF]]
  refine ⟨fun R => C * (AF + BP R) * BS R, fun R => C * BS R,
    fun R hR => mul_nonneg (mul_nonneg hC (add_nonneg hAF (hBP R hR))) (hBS R hR),
    fun R hR => mul_nonneg hC (hBS R hR), ?_⟩
  intro g₁ P htie δ hδ_le hδ_nonneg hbound R A hR hA hP2 hP3
  exact lieFirstOrderBackgroundCoefficient_le g₀ g₁ gB 2 P htie hA hAF
    (hBP R hR) (hBS R hR) hP3 hFix (hpb P R hR hP2)
    (hsharp g₁ P htie hδ_le hδ_nonneg hbound R hR hP2)
    (C := C) (happ)

private theorem psi_h2_uniform
    (hDim : Module.finrank ℝ E = 3)
    (gBase : SmoothRiemannianMetric I M) {Λ : ℝ} (hΛ : 1 ≤ Λ)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ B0 B1 : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B0 R) ∧
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B1 R) ∧
      ∀ g₀ : SmoothRiemannianMetric I M,
        MetricUniformEquivalentOn (I := I) Set.univ gBase g₀ Λ →
        MetricCovDerivOrderBoundOn (I := I) Set.univ 1 g₀ gBase Λ →
        MetricCovDerivOrderBoundOn (I := I) Set.univ 2 g₀ gBase Λ →
        MetricCovDerivOrderBoundOn (I := I) Set.univ 3 g₀ gBase Λ →
        ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2),
          (∀ (y : M) (v w : TangentSpace I y),
            g₁.inner y v w = g₀.inner y v w +
              ccTensorBilinSymm (I := I) g₀ P y v w) →
          ∀ {δ : ℝ}, δ ≤ δ₀ → 0 ≤ δ →
          gFibreOpBound (I := I) (M := M) g₀
              (ccTensorBilinSymm (I := I) g₀ P) δ →
          ∀ (R A : ℝ), 0 ≤ R → 0 ≤ A →
          (∑ j ∈ Finset.range 3,
            ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) ≤ R ^ 2 →
          (∑ j ∈ Finset.range 4,
            ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) ≤ A ^ 2 →
          (∑ i ∈ Finset.range 3,
            ‖iteratedCovGrad (I := I) g₀ 1 2 i
              (deTurckLieFirstOrderBackgroundCoefficient (I := I) (M := M) g₀ g₁ gBase)‖ ^ 2) ≤
            (B0 R + B1 R * A) ^ 2 := by
  classical
  have hΛ0 : 0 ≤ Λ := le_trans (by norm_num) hΛ
  obtain ⟨BP, hBP, hpb⟩ :=
    pbLow_h2_uniform (I := I) (M := M) hDim gBase hΛ
  obtain ⟨BS, hBS, hsharp⟩ :=
    sharp_h2_uniform (E := E) (H := H) (I := I) (M := M) hDim gBase hΛ0 hδ₀
  obtain ⟨C, hC, happ⟩ :=
    operatorFieldComposition_h2_h2_to_h2_uniform_bound (E := E) (H := H) (I := I) (M := M) hDim gBase hΛ 1 1 2
  obtain ⟨Fc, hFc, hfix⟩ :=
    connFix_h2_uniform (E := E) (H := H) (I := I) (M := M) hDim gBase hΛ
  refine ⟨fun R => C * (Fc + BP R) * BS R, fun R => C * BS R,
    fun R hR => mul_nonneg (mul_nonneg hC (add_nonneg hFc (hBP R hR))) (hBS R hR),
    fun R hR => mul_nonneg hC (hBS R hR), ?_⟩
  intro g₀ hEq hjet1 hjet2 hjet3 g₁ P htie δ hδ_le hδ_nonneg hbound R A hR hA hP2 hP3
  have hFix : covariantJetNormSq g₀ 2 (metricLoweredConnectionDifferenceCoefficient g₀ gBase) ≤ Fc ^ 2 :=
    (Finset.sum_congr rfl fun i _ =>
      normSq_iteratedCovGrad_metricLoweredConnectionDifferenceCoefficient g₀ gBase i).le.trans
      (hfix g₀ hEq hjet1 hjet2 hjet3)
  exact lieFirstOrderBackgroundCoefficient_le g₀ g₁ gBase 2 P htie hA hFc
    (hBP R hR) (hBS R hR) hP3 hFix (hpb g₀ hEq hjet1 hjet2 hjet3 P R hR hP2)
    (hsharp g₀ hEq hjet1 hjet2 g₁ P htie hδ_le hδ_nonneg hbound R hR hP2)
    (C := C) (happ g₀ hEq hjet1 hjet2)

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
protected theorem Internal.traceHessian_eq
    (g₀ g₁ : SmoothRiemannianMetric I M) :
    traceHessianCoeff (I := I) (M := M) g₀ g₁ =
      reindexedPureTrace g₀ g₁ 2 traceHessianSlotPerm := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  rw [traceHessianCoeff_toSection, reindexedPureTrace,
    reindexCoefficientInputSlots_toSection]
  apply ContinuousLinearMap.ext
  intro D
  rw [reindexCoefficientInputSlotsFiber_apply, traceHessianFib,
    ContinuousLinearMap.comp_apply, domDomCongrFib_apply]
  rfl

omit [NeZero (Module.finrank ℝ E)] in
private theorem lieFirstOrderPiece_le_of_composition
    (g₀ : SmoothRiemannianMetric I M) {m : ℕ} {C : ℝ}
    (happ : ∀ (X : SmoothCcTensor g₀ 4 2) (Y : SmoothCcTensor g₀ 3 4) (a b : ℝ),
      0 ≤ a → 0 ≤ b → covariantJetNormSq g₀ m X ≤ a ^ 2 →
      covariantJetNormSq g₀ m Y ≤ b ^ 2 →
      covariantJetNormSq g₀ m (ccOperatorFieldComp g₀ 3 4 2 X Y) ≤ (C * a * b) ^ 2)
    (g₁ : SmoothRiemannianMetric I M)
    (σ : Equiv.Perm (Fin 4)) (ρ : Equiv.Perm (Fin 3))
    (Ψ : SmoothCcTensor g₀ 1 2) (T Q : ℝ) (hT : 0 ≤ T) (hQ : 0 ≤ Q)
    (hTrace : covariantJetNormSq g₀ m (deTurckLieTraceCoeff g₀ g₁ σ) ≤ T ^ 2)
    (hΨ : covariantJetNormSq g₀ m Ψ ≤ Q ^ 2) :
    covariantJetNormSq g₀ m (deTurckLieTraceCoeffPiece g₀ g₁ σ ρ Ψ) ≤
      (C * T * (Real.sqrt ((Module.finrank ℝ E : ℝ) ^ 2) * Q)) ^ 2 := by
  rw [deTurckLieTraceCoeffPiece, covariantJetNormSq_reindexCoefficientInputSlots]
  refine happ _ _ _ _ hT (mul_nonneg (Real.sqrt_nonneg _) hQ) hTrace ?_
  simpa only [slotExtendIter, Nat.reduceAdd] using
    covariantJetNormSq_slotExtendIter_le_sq (m := m) g₀ 1 2 2 Ψ Q hΨ

theorem piece_h2_uniform
    (hDim : Module.finrank ℝ E = 3)
    (gBase : SmoothRiemannianMetric I M) {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ g₀ : SmoothRiemannianMetric I M,
        MetricUniformEquivalentOn (I := I) Set.univ gBase g₀ Λ →
        MetricCovDerivOrderBoundOn (I := I) Set.univ 1 g₀ gBase Λ →
        MetricCovDerivOrderBoundOn (I := I) Set.univ 2 g₀ gBase Λ →
        ∀ (g₁ : SmoothRiemannianMetric I M)
          (σ : Equiv.Perm (Fin 4)) (ρ : Equiv.Perm (Fin 3))
          (Ψ : SmoothCcTensor g₀ 1 2) (T Q : ℝ),
          0 ≤ T → 0 ≤ Q →
          (∑ i ∈ Finset.range 3,
            ‖iteratedCovGrad (I := I) g₀ 4 2 i
              (deTurckLieTraceCoeff (I := I) (M := M) g₀ g₁ σ)‖ ^ 2) ≤
              T ^ 2 →
          (∑ i ∈ Finset.range 3,
            ‖iteratedCovGrad (I := I) g₀ 1 2 i Ψ‖ ^ 2) ≤ Q ^ 2 →
          (∑ i ∈ Finset.range 3,
            ‖iteratedCovGrad (I := I) g₀ 3 2 i
              (deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ σ ρ Ψ)‖ ^ 2) ≤
            (C * T *
              (Real.sqrt ((Module.finrank ℝ E : ℝ) ^ 2) * Q)) ^ 2 := by
  classical
  obtain ⟨C, hC, happ⟩ :=
    operatorFieldComposition_h2_h2_to_h2_uniform_bound (E := E) (H := H) (I := I) (M := M) hDim gBase hΛ 3 4 2
  refine ⟨C, hC, ?_⟩
  intro g₀ hEq hjet1 hjet2
  exact lieFirstOrderPiece_le_of_composition g₀ (m := 2) (C := C) (happ g₀ hEq hjet1 hjet2)

omit [NeZero (Module.finrank ℝ E)] in
private theorem lieFirstOrderCoefficient_le_of_pieces
    (g₀ g₁ gB : SmoothRiemannianMetric I M) (m : ℕ)
    {C T F U V X Y A : ℝ} (hC : 0 ≤ C) (hT : 0 ≤ T) (hF : 0 ≤ F)
    (hU : 0 ≤ U) (hV : 0 ≤ V) (hX : 0 ≤ X) (hY : 0 ≤ Y) (hA : 0 ≤ A)
    (hTrace : covariantJetNormSq g₀ m (traceHessianCoeff g₀ g₁) ≤ T ^ 2)
    (hConn : covariantJetNormSq g₀ m (metricLoweredConnectionDifferenceCoefficient g₀ g₁)
      ≤ (U + V * A) ^ 2)
    (hFix : covariantJetNormSq g₀ m (deTurckLieFirstOrderBackgroundConnectionDifference g₀ g₀ gB) ≤ F ^ 2)
    (hPsi : covariantJetNormSq g₀ m (deTurckLieFirstOrderBackgroundCoefficient g₀ g₁ gB)
      ≤ (X + Y * A) ^ 2)
    (hpiece : ∀ (σ : Equiv.Perm (Fin 4)) (ρ : Equiv.Perm (Fin 3))
      (Ψ : SmoothCcTensor g₀ 1 2) (t q : ℝ),
      0 ≤ t → 0 ≤ q → covariantJetNormSq g₀ m (deTurckLieTraceCoeff g₀ g₁ σ) ≤ t ^ 2 →
      covariantJetNormSq g₀ m Ψ ≤ q ^ 2 →
      covariantJetNormSq g₀ m (deTurckLieTraceCoeffPiece g₀ g₁ σ ρ Ψ) ≤
        (C * t * (Real.sqrt ((Module.finrank ℝ E : ℝ) ^ 2) * q)) ^ 2) :
    covariantJetNormSq g₀ m (deTurckLieFirstOrderCoeff g₀ g₁ gB) ≤
      (C * T * (Real.sqrt ((Module.finrank ℝ E : ℝ) ^ 2) * (12 * U + 2 * X + F)) +
       C * T * (Real.sqrt ((Module.finrank ℝ E : ℝ) ^ 2) * (12 * V + 2 * Y)) * A) ^ 2 := by
  have ht (σ) : covariantJetNormSq g₀ m (deTurckLieTraceCoeff g₀ g₁ σ) ≤ T ^ 2 :=
    (Finset.sum_congr rfl fun i _ =>
      lieFirstOrder_normSq_iteratedCovGrad_dLTC_eq g₀ g₁ σ i).le.trans hTrace
  have hc : covariantJetNormSq g₀ m (connectionDifferenceSection g₁ g₀) ≤ (U + V * A) ^ 2 :=
    (Finset.sum_congr rfl fun i _ =>
      (normSq_iteratedCovGrad_metricLoweredConnectionDifferenceCoefficient g₀ g₁ i).symm).le.trans hConn
  have hbc : 0 ≤ U + V * A := by positivity
  have hbp : 0 ≤ X + Y * A := by positivity
  have hbg : covariantJetNormSq g₀ m (deTurckLieFirstOrderBackgroundConnectionDifference g₀ g₁ gB)
      ≤ (U + V * A + F) ^ 2 := by
    rw [lieFirstOrder_connectionDifferenceBackground_decomp]
    exact covariantJetNormSq_add_le_sq g₀ hbc hF hc hFix
  have hnn (q : ℝ) (hq : 0 ≤ q) : 0 ≤ C * T * (Real.sqrt ((Module.finrank ℝ E : ℝ) ^ 2) * q) :=
    mul_nonneg (mul_nonneg hC hT) (mul_nonneg (Real.sqrt_nonneg _) hq)
  have h := deTurckLieFirstOrderCoeff_jet_le (ι := Unit) g₀ (fun _ => g₁) (fun _ => gB)
    m (Pi.evalAddMonoidHom _ ()) (hnn _ hbc) (hnn _ hbp) (hnn _ (add_nonneg hbc hF))
    (fun σ ρ => hpiece σ ρ _ _ _ hT hbc (ht σ) hc)
    (fun σ => hpiece σ (Equiv.refl _) _ _ _ hT hbp (ht σ) hPsi)
    (hpiece lieFirstOrderSigmaC lieFirstOrderRhoSlot0 _ _ _ hT (add_nonneg hbc hF)
      (ht _) hbg)
  refine h.trans_eq ?_
  ring

theorem deTurckLieFirstOrder_h2_tame_bound
    (hDim : Module.finrank ℝ E = 3)
    (g₀ gB : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ B0 B1 : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B0 R) ∧
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B1 R) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w +
            ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ_nonneg : 0 ≤ δ)
        (_hbound : metricCauchySchwarzBound (I := I) (M := M) g₀
          (ccTensorBilinSymm (I := I) g₀ P) δ)
        (R A : ℝ), 0 ≤ R → 0 ≤ A →
        (∑ j ∈ Finset.range 3,
          ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) ≤ R ^ 2 →
        (∑ j ∈ Finset.range 4,
          ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) ≤ A ^ 2 →
        (∑ i ∈ Finset.range 3,
          ‖iteratedCovGrad (I := I) g₀ 3 2 i
            (deTurckLieFirstOrderCoeff (I := I) (M := M) g₀ g₁ gB)‖ ^ 2) ≤
          (B0 R + B1 R * A) ^ 2 := by
  classical
  obtain ⟨Bt, hBt, htrace⟩ :=
    trace_h2 2 hDim g₀ hδ₀
  obtain ⟨Bc0, Bc1, hBc0, hBc1, hconn⟩ :=
    connLow_tame (I := I) (M := M) hDim g₀ hδ₀
  obtain ⟨Bp0, Bp1, hBp0, hBp1, hpsi⟩ :=
    psi_h2_tame (I := I) (M := M) hDim g₀ gB hδ₀
  obtain ⟨C, hC, happ⟩ := operator_field_composition_h2_h2_to_h2_bound hDim g₀ 3 4 2
  let FixCd : SmoothCcTensor g₀ 1 2 :=
    deTurckLieFirstOrderBackgroundConnectionDifference g₀ g₀ gB
  let QF : ℝ := covariantJetNormSq g₀ 2 FixCd
  have hQF : 0 ≤ QF := Finset.sum_nonneg fun i _ => sq_nonneg _
  let AF : ℝ := Real.sqrt QF
  have hAF : 0 ≤ AF := Real.sqrt_nonneg _
  have hFix : covariantJetNormSq g₀ 2 FixCd ≤ AF ^ 2 := by
    change QF ≤ AF ^ 2
    rw [show AF ^ 2 = QF by simp only [AF, Real.sq_sqrt hQF]]
  let S := Real.sqrt ((Module.finrank ℝ E : ℝ) ^ 2)
  have hS : 0 ≤ S := Real.sqrt_nonneg _
  refine ⟨fun R => C * Bt R * (S * (12 * Bc0 R + 2 * Bp0 R + AF)),
    fun R => C * Bt R * (S * (12 * Bc1 R + 2 * Bp1 R)), ?_, ?_, ?_⟩
  · intro R hR
    have := hBt R hR
    have := hBc0 R hR
    have := hBp0 R hR
    positivity
  · intro R hR
    have := hBt R hR
    have := hBc1 R hR
    have := hBp1 R hR
    positivity
  intro g₁ P htie δ hδ_le hδ_nonneg hbound R A hR hA hP2 hP3
  refine lieFirstOrderCoefficient_le_of_pieces g₀ g₁ gB 2 hC (hBt R hR) hAF
    (hBc0 R hR) (hBc1 R hR) (hBp0 R hR) (hBp1 R hR) hA ?_ ?_ hFix ?_ (lieFirstOrderPiece_le_of_composition g₀ (m := 2) (C := C) happ g₁)
  · rw [Internal.traceHessian_eq g₀ g₁]
    exact htrace g₁ P htie hδ_le hδ_nonneg hbound traceHessianSlotPerm R hR hP2
  · exact hconn g₁ P htie hδ_le hδ_nonneg hbound R A hR hA hP2 hP3
  · exact hpsi g₁ P htie hδ_le hδ_nonneg hbound R A hR hA hP2 hP3

theorem deTurckLieFirstOrder_h2_uniform_bound
    (hDim : Module.finrank ℝ E = 3)
    (gBase : SmoothRiemannianMetric I M) {Λ : ℝ} (hΛ : 1 ≤ Λ)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ B0 B1 : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B0 R) ∧
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B1 R) ∧
      ∀ g₀ : SmoothRiemannianMetric I M,
        MetricUniformEquivalentOn (I := I) Set.univ gBase g₀ Λ →
        MetricCovDerivOrderBoundOn (I := I) Set.univ 1 g₀ gBase Λ →
        MetricCovDerivOrderBoundOn (I := I) Set.univ 2 g₀ gBase Λ →
        MetricCovDerivOrderBoundOn (I := I) Set.univ 3 g₀ gBase Λ →
        ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2),
          (∀ (y : M) (v w : TangentSpace I y),
            g₁.inner y v w = g₀.inner y v w +
              ccTensorBilinSymm (I := I) g₀ P y v w) →
          ∀ {δ : ℝ}, δ ≤ δ₀ → 0 ≤ δ →
          gFibreOpBound (I := I) (M := M) g₀
              (ccTensorBilinSymm (I := I) g₀ P) δ →
          ∀ (R A : ℝ), 0 ≤ R → 0 ≤ A →
          (∑ j ∈ Finset.range 3,
            ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) ≤ R ^ 2 →
          (∑ j ∈ Finset.range 4,
            ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) ≤ A ^ 2 →
          (∑ i ∈ Finset.range 3,
            ‖iteratedCovGrad (I := I) g₀ 3 2 i
              (deTurckLieFirstOrderCoeff (I := I) (M := M) g₀ g₁ gBase)‖ ^ 2) ≤
            (B0 R + B1 R * A) ^ 2 := by
  classical
  have hΛ0 : 0 ≤ Λ := le_trans (by norm_num) hΛ
  obtain ⟨Bt, hBt, htrace⟩ :=
    trace_h2_uniform 2 hDim gBase hΛ0 hδ₀
  obtain ⟨Bc0, Bc1, hBc0, hBc1, hconn⟩ :=
    connLow_tame_uniform (I := I) (M := M) hDim gBase hΛ0 hδ₀
  obtain ⟨Bp0, Bp1, hBp0, hBp1, hpsi⟩ :=
    psi_h2_uniform (I := I) (M := M) hDim gBase hΛ hδ₀
  obtain ⟨C, hC, hpiece⟩ :=
    piece_h2_uniform (I := I) (M := M) hDim gBase hΛ
  obtain ⟨F, hF, hfix⟩ :=
    lieFix_h2_uniform (I := I) (M := M) hDim gBase hΛ
  let S := Real.sqrt ((Module.finrank ℝ E : ℝ) ^ 2)
  have hS : 0 ≤ S := Real.sqrt_nonneg _
  refine ⟨fun R => C * Bt R * (S * (12 * Bc0 R + 2 * Bp0 R + F)),
    fun R => C * Bt R * (S * (12 * Bc1 R + 2 * Bp1 R)), ?_, ?_, ?_⟩
  · intro R hR
    have := hBt R hR
    have := hBc0 R hR
    have := hBp0 R hR
    positivity
  · intro R hR
    have := hBt R hR
    have := hBc1 R hR
    have := hBp1 R hR
    positivity
  intro g₀ hEq hjet1 hjet2 hjet3 g₁ P htie δ hδ_le hδ_nonneg hbound R A hR hA hP2 hP3
  refine lieFirstOrderCoefficient_le_of_pieces g₀ g₁ gBase 2 hC (hBt R hR) hF
    (hBc0 R hR) (hBc1 R hR) (hBp0 R hR) (hBp1 R hR) hA ?_ ?_ (hfix g₀ hEq hjet1 hjet2 hjet3) ?_ (hpiece g₀ hEq hjet1 hjet2 g₁)
  · rw [Internal.traceHessian_eq g₀ g₁]
    exact htrace g₀ hEq hjet1 hjet2 g₁ P htie hδ_le hδ_nonneg hbound traceHessianSlotPerm R hR hP2
  · exact hconn g₀ hEq hjet1 hjet2 g₁ P htie hδ_le hδ_nonneg hbound R A hR hA hP2 hP3
  · exact hpsi g₀ hEq hjet1 hjet2 hjet3 g₁ P htie hδ_le hδ_nonneg hbound R A hR hA hP2 hP3

theorem deTurckLieFirstOrder_h2_bound
    (hDim : Module.finrank ℝ E = 3)
    (g₀ gB : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ B : ℝ → ℝ,
      (∀ A : ℝ, 0 ≤ A → 0 ≤ B A) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w +
            ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ_nonneg : 0 ≤ δ)
        (_hbound : metricCauchySchwarzBound (I := I) (M := M) g₀
          (ccTensorBilinSymm (I := I) g₀ P) δ)
        (A : ℝ), 0 ≤ A →
        (∑ j ∈ Finset.range 4,
          ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) ≤ A ^ 2 →
        (∑ i ∈ Finset.range 3,
          ‖iteratedCovGrad (I := I) g₀ 3 2 i
            (deTurckLieFirstOrderCoeff (I := I) (M := M) g₀ g₁ gB)‖ ^ 2) ≤
          (B A) ^ 2 := by
  obtain ⟨B0, B1, hB0, hB1, htame⟩ :=
    deTurckLieFirstOrder_h2_tame_bound (I := I) (M := M) hDim g₀ gB hδ₀
  let B : ℝ → ℝ := fun A => B0 A + B1 A * A
  refine ⟨B, fun A hA =>
    add_nonneg (hB0 A hA) (mul_nonneg (hB1 A hA) hA), ?_⟩
  intro g₁ P htie δ hδ_le hδ_nonneg hbound A hA hP3
  have hP2 : (∑ j ∈ Finset.range 3,
      ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) ≤ A ^ 2 := by
    exact (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_subset_range.mpr (by omega))
      (fun j _ _ => sq_nonneg _)).trans hP3
  simpa only [B] using htame g₁ P htie hδ_le hδ_nonneg hbound
    A A hA hA hP2 hP3

end DifferentialGeometry.PDE.RicciFlow

end
