/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.RHS.Bounds.SobolevOneLipschitz
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.PathLowerBounds
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.PrincipalPath.Decomposition
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.Remainder.PrincipalTerm.TameBounds

open DifferentialGeometry.TensorMetric
  (riemannianFiberNormSq)
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Analysis.Spectral
    DifferentialGeometry.Analysis.Spectral.DeTurckCoefficients
    DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Bundle Manifold Set DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry.PDE.RicciFlow


open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
variable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

theorem rem_h0_lip {ι : Type*}
    (gBase : SmoothRiemannianMetric I M)
    (gSeq : ι → SmoothRiemannianMetric I M) (D : LowRegularityCoefficientBounds)
    (hD : HasLowRegularityCoefficientBounds (I := I) gBase gSeq D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k₁ k₂ : ι,
      ‖ccTensorToHs (I := I) (M := M) gBase 2 (0 : ℝ)
        ((deTurckRHSSectionBackground (I := I) gBase (gSeq k₁) -
            deTurckRHSSectionBackground (I := I) gBase (gSeq k₂)) -
          rawTensorConnLapSmooth (I := I) gBase 0 2
            (metricCcTensor (I := I) (M := M) gBase (gSeq k₁) -
              metricCcTensor (I := I) (M := M) gBase (gSeq k₂)))‖ ≤
        C * ‖ccTensorToHs (I := I) (M := M) gBase 2 (2 : ℝ)
          (metricCcTensor (I := I) (M := M) gBase (gSeq k₁) -
            metricCcTensor (I := I) (M := M) gBase (gSeq k₂))‖ := by
  obtain ⟨Crhs, hCrhs, hrhs⟩ := rhs_h0_lip (I := I) (M := M) gBase gSeq D hD
  refine ⟨Crhs + 1, add_nonneg hCrhs zero_le_one, ?_⟩
  intro k₁ k₂
  let U : SmoothCcTensor gBase 0 2 :=
    metricCcTensor (I := I) (M := M) gBase (gSeq k₁) -
      metricCcTensor (I := I) (M := M) gBase (gSeq k₂)
  let S : SmoothCcTensor gBase 0 2 :=
    deTurckRHSSectionBackground (I := I) gBase (gSeq k₁) -
      deTurckRHSSectionBackground (I := I) gBase (gSeq k₂)
  have hrhs' : ‖ccTensorToHs (I := I) (M := M) gBase 2 (0 : ℝ) S‖ ≤
      Crhs * ‖ccTensorToHs (I := I) (M := M) gBase 2 (2 : ℝ) U‖ := by
    simpa only [S, U] using hrhs k₁ k₂
  have hlap := ccTensorToHs_rawTensorConnLapSmooth_le
    (I := I) (M := M) gBase (0 : ℝ) U
  change ‖ccTensorToHs (I := I) (M := M) gBase 2 (0 : ℝ)
      (rawTensorConnLapSmooth (I := I) gBase 0 2 U)‖ ≤
    ‖ccTensorToHs (I := I) (M := M) gBase 2 ((0 : ℝ) + 2) U‖ at hlap
  have hlap' : ‖ccTensorToHs (I := I) (M := M) gBase 2 (0 : ℝ)
        (rawTensorConnLapSmooth (I := I) gBase 0 2 U)‖ ≤
      ‖ccTensorToHs (I := I) (M := M) gBase 2 (2 : ℝ) U‖ := by
    have h02 : (0 : ℝ) + 2 = 2 := by norm_num
    rw [h02] at hlap
    exact hlap
  change ‖ccTensorToHs (I := I) (M := M) gBase 2 (0 : ℝ)
      (S - rawTensorConnLapSmooth (I := I) gBase 0 2 U)‖ ≤
    (Crhs + 1) * ‖ccTensorToHs (I := I) (M := M) gBase 2 (2 : ℝ) U‖
  have hsub : ccTensorToHs (I := I) (M := M) gBase 2 (0 : ℝ)
        (S - rawTensorConnLapSmooth (I := I) gBase 0 2 U) =
      ccTensorToHs (I := I) (M := M) gBase 2 (0 : ℝ) S -
        ccTensorToHs (I := I) (M := M) gBase 2 (0 : ℝ)
          (rawTensorConnLapSmooth (I := I) gBase 0 2 U) := by
    have hneg : ccTensorToHs (I := I) (M := M) gBase 2 (0 : ℝ)
          (-rawTensorConnLapSmooth (I := I) gBase 0 2 U) =
        -ccTensorToHs (I := I) (M := M) gBase 2 (0 : ℝ)
          (rawTensorConnLapSmooth (I := I) gBase 0 2 U) := by
      rw [show -rawTensorConnLapSmooth (I := I) gBase 0 2 U =
          (-1 : ℝ) • rawTensorConnLapSmooth (I := I) gBase 0 2 U by simp,
        ccTensorToHs_smul]
      simp
    rw [sub_eq_add_neg, ccTensorToHs_add, hneg]
    rfl
  rw [hsub]
  calc
    ‖ccTensorToHs (I := I) (M := M) gBase 2 (0 : ℝ) S -
        ccTensorToHs (I := I) (M := M) gBase 2 (0 : ℝ)
          (rawTensorConnLapSmooth (I := I) gBase 0 2 U)‖
        ≤ ‖ccTensorToHs (I := I) (M := M) gBase 2 (0 : ℝ) S‖ +
          ‖ccTensorToHs (I := I) (M := M) gBase 2 (0 : ℝ)
            (rawTensorConnLapSmooth (I := I) gBase 0 2 U)‖ := norm_sub_le _ _
    _ ≤ Crhs * ‖ccTensorToHs (I := I) (M := M) gBase 2 (2 : ℝ) U‖ +
          ‖ccTensorToHs (I := I) (M := M) gBase 2 (2 : ℝ) U‖ :=
      add_le_add hrhs' hlap'
    _ = (Crhs + 1) *
          ‖ccTensorToHs (I := I) (M := M) gBase 2 (2 : ℝ) U‖ := by ring

theorem rem_h1_of_jets
    (hDim : Module.finrank ℝ E = 3)
    (g₀ g_bg : SmoothRiemannianMetric I M) :
    ∃ ρ Ctop Clow Ccoef : ℝ,
      0 < ρ ∧ 0 ≤ Ctop ∧ 0 ≤ Clow ∧ 0 ≤ Ccoef ∧
      ∀ (T T' : SmoothCcTensor g₀ 0 2)
        (_hTsymm : ∀ (x : M) (v w : TangentSpace I x),
          smoothCcTensorBilinForm g₀ T x v w =
            smoothCcTensorBilinForm g₀ T x w v)
        (_hT'symm : ∀ (x : M) (v w : TangentSpace I x),
          smoothCcTensorBilinForm g₀ T' x v w =
            smoothCcTensorBilinForm g₀ T' x w v)
        {δ : ℝ} (hδ_lt : δ < 1)
        (hδ : metricCauchySchwarzBound g₀
          (ccTensorBilinSymm g₀ T) δ)
        {δ' : ℝ} (hδ'_lt : δ' < 1)
        (hδ' : metricCauchySchwarzBound g₀
          (ccTensorBilinSymm g₀ T') δ')
        {R : ℝ} (_hR : 0 ≤ R) (_hRρ : R ≤ ρ)
        (_hT : ‖ccTensorToHs g₀ 2 (2 : ℝ) T‖ ≤ R)
        (_hT' : ‖ccTensorToHs g₀ 2 (2 : ℝ) T'‖ ≤ R)
        (A₀ A₁ : ℝ) (_hA₀ : 0 ≤ A₀) (_hA₁ : 0 ≤ A₁)
        (_hΦ₀ : covariantJetNormSq g₀ 1
          (ricciDeTurckRemainderZeroOrderPathIntegral g₀ g_bg T T'
            hδ_lt hδ hδ'_lt hδ') ≤ A₀ ^ 2)
        (_hΦ₁ : covariantJetNormSq g₀ 2
          (ricciDeTurckRemainderFirstOrderPathIntegral g₀ g_bg T T'
            hδ_lt hδ hδ'_lt hδ') ≤ A₁ ^ 2),
        ‖ccTensorToHs g₀ 2 (1 : ℝ)
          ((deTurckRHSAtMetricPerturbation g₀ g_bg T hδ_lt hδ -
              deTurckRHSAtMetricPerturbation g₀ g_bg T' hδ'_lt hδ') -
            rawTensorConnLapSmooth g₀ 0 2 (T - T'))‖ ≤
          Ctop * R * ‖ccTensorToHs g₀ 2 (3 : ℝ) (T - T')‖ +
            (Clow + Ccoef * (A₀ + A₁)) *
              ‖ccTensorToHs g₀ 2 (2 : ℝ) (T - T')‖ := by
  obtain ⟨ρ, Ctop, Clow, hρ, hCtop, hClow, htop⟩ :=
    top_path_ball_h1 hDim g₀
  obtain ⟨Ccoef, hCcoef, hlower⟩ := lower_jet_h1 hDim g₀
  refine ⟨ρ, Ctop, Clow, Ccoef, hρ, hCtop, hClow, hCcoef, ?_⟩
  intro T T' hTsymm hT'symm δ hδ_lt hδ δ' hδ'_lt hδ' R hR hRρ hT hT'
    A₀ A₁ hA₀ hA₁ hΦ₀ hΦ₁
  let U : SmoothCcTensor g₀ 0 2 := T - T'
  let Φ₀ : SmoothCcTensor g₀ 2 2 :=
    ricciDeTurckRemainderZeroOrderPathIntegral g₀ g_bg T T' hδ_lt hδ hδ'_lt hδ'
  let Φ₁ : SmoothCcTensor g₀ 3 2 :=
    ricciDeTurckRemainderFirstOrderPathIntegral g₀ g_bg T T' hδ_lt hδ hδ'_lt hδ'
  let Φ₂ : SmoothCcTensor g₀ 4 2 :=
    rhsTopPathIntegral g₀ T T' hδ_lt hδ hδ'_lt hδ'
  have hpath :
      deTurckRHSAtMetricPerturbation g₀ g_bg T hδ_lt hδ -
          deTurckRHSAtMetricPerturbation g₀ g_bg T' hδ'_lt hδ' =
        operatorFieldApply g₀ 2 2 Φ₀
            (iteratedCovGrad g₀ 0 2 0 U) +
          operatorFieldApply g₀ 3 2 Φ₁
            (iteratedCovGrad g₀ 0 2 1 U) +
          operatorFieldApply g₀ 4 2 Φ₂
            (iteratedCovGrad g₀ 0 2 2 U) := by
    simpa only [U, Φ₀, Φ₁, Φ₂] using
      de_turck_rhs_at_metric_perturbation_sub_eq_path_integrals g₀ g_bg T T'
        hTsymm hT'symm hδ_lt hδ hδ'_lt hδ'
  simp only [iteratedCovGrad_succ, iteratedCovGrad_zero] at hpath
  have hlow := hlower Φ₀ Φ₁ U A₀ A₁ hA₀ hA₁ hΦ₀ hΦ₁
  have hhigh := htop T T' hδ_lt hδ hδ'_lt hδ' hR hRρ hT hT' U
  rw [hpath, add_sub_assoc, ccTensorToHs_add]
  refine (norm_add_le _ _).trans ((add_le_add hlow hhigh).trans ?_)
  change Ccoef * (A₀ + A₁) * ‖ccTensorToHs g₀ 2 2 U‖ +
    (Ctop * R * ‖ccTensorToHs g₀ 2 3 U‖ + Clow * ‖ccTensorToHs g₀ 2 2 U‖) ≤
      Ctop * R * ‖ccTensorToHs g₀ 2 3 U‖ +
      (Clow + Ccoef * (A₀ + A₁)) * ‖ccTensorToHs g₀ 2 2 U‖
  exact le_of_eq (by ring)

open DifferentialGeometry.Integral.Measure (riemannianVolumeMeasure)

theorem rem_h1_of_bounds
    (hDim : Module.finrank ℝ E = 3)
    (g₀ g_bg : SmoothRiemannianMetric I M) :
    ∃ ρ Ctop Clow Ccoef : ℝ,
      0 < ρ ∧ 0 ≤ Ctop ∧ 0 ≤ Clow ∧ 0 ≤ Ccoef ∧
      ∀ (T T' : SmoothCcTensor g₀ 0 2)
        (_hTsymm : ∀ (x : M) (v w : TangentSpace I x),
          smoothCcTensorBilinForm g₀ T x v w =
            smoothCcTensorBilinForm g₀ T x w v)
        (_hT'symm : ∀ (x : M) (v w : TangentSpace I x),
          smoothCcTensorBilinForm g₀ T' x v w =
            smoothCcTensorBilinForm g₀ T' x w v)
        {δ : ℝ} (hδ_lt : δ < 1)
        (hδ : metricCauchySchwarzBound g₀
          (ccTensorBilinSymm g₀ T) δ)
        {δ' : ℝ} (hδ'_lt : δ' < 1)
        (hδ' : metricCauchySchwarzBound g₀
          (ccTensorBilinSymm g₀ T') δ')
        {R : ℝ} (_hR : 0 ≤ R) (_hRρ : R ≤ ρ)
        (_hT : ‖ccTensorToHs g₀ 2 (2 : ℝ) T‖ ≤ R)
        (_hT' : ‖ccTensorToHs g₀ 2 (2 : ℝ) T'‖ ≤ R)
        (B₀ B₀' B₁ : ℝ) (_hB₀ : 0 ≤ B₀) (_hB₀' : 0 ≤ B₀') (_hB₁ : 0 ≤ B₁)
        (_hΦ₀ : ∀ x : M,
          riemannianFiberNormSq g₀ 2 2 x
            ((ricciDeTurckRemainderZeroOrderPathIntegral g₀ g_bg T T'
              hδ_lt hδ hδ'_lt hδ').toSection x) ≤ B₀ ^ 2)
        (_hΦ₀' : ‖covGrad g₀ 2 2
          (ricciDeTurckRemainderZeroOrderPathIntegral g₀ g_bg T T'
            hδ_lt hδ hδ'_lt hδ')‖ ≤ B₀')
        (_hΦ₁ : covariantJetNormSq g₀ 2
          (ricciDeTurckRemainderFirstOrderPathIntegral g₀ g_bg T T'
            hδ_lt hδ hδ'_lt hδ') ≤ B₁ ^ 2),
        ‖ccTensorToHs g₀ 2 (1 : ℝ)
          ((deTurckRHSAtMetricPerturbation g₀ g_bg T
                hδ_lt hδ -
              deTurckRHSAtMetricPerturbation g₀ g_bg T'
                hδ'_lt hδ') -
            rawTensorConnLapSmooth g₀ 0 2 (T - T'))‖ ≤
          Ctop * R * ‖ccTensorToHs g₀ 2 (3 : ℝ) (T - T')‖ +
            (Clow + Ccoef * (B₀ + B₀' + B₁)) *
              ‖ccTensorToHs g₀ 2 (2 : ℝ) (T - T')‖ := by
  obtain ⟨ρ, Ct, Cl, C, hρ, hCt, hCl, hC, h⟩ := rem_h1_of_jets hDim g₀ g_bg
  let v := Real.sqrt (riemannianVolumeMeasure I M g₀ Set.univ).toReal
  have hv : 0 ≤ v := Real.sqrt_nonneg _
  refine ⟨ρ, Ct, Cl, C * (v + 1), hρ, hCt, hCl, by positivity, ?_⟩
  intro T T' hT₀ hT₁ δ hδ₀ hδ δ' hδ₁ hδ' R hR hRρ hT hT'
    B₀ B₀' B₁ hB₀ hB₀' hB₁ hΦ₀ hgrad hΦ₁
  refine (h T T' hT₀ hT₁ hδ₀ hδ hδ₁ hδ' hR hRρ hT hT' (B₀ * v + B₀') B₁
    (by positivity) hB₁
    (covariantJetNormSq_one_le_of_fiberNorm g₀ _ hB₀ hB₀' hΦ₀ hgrad) hΦ₁).trans ?_
  gcongr _ + (_ + ?_) * _
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (by
    nlinarith [mul_nonneg hv hB₀', mul_nonneg hv hB₁]) hC

end DifferentialGeometry.PDE.RicciFlow
