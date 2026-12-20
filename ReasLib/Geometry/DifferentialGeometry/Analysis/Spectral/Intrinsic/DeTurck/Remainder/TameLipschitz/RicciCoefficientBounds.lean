/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.MetricPrincipalDefect.Deviation
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.TensorHilbert.CovariantJet.Basic
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Parametric.JetIntegral
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.Remainder.Defs
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.MoserTameProduct
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.GagliardoNirenberg.ProductTwoTerm
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.OperatorField.Bounds.FiberNormJets
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Iterated.Linear
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Parametric.JointSmoothness
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.UniformChartBounds.FiberNorm.RawComponentBound
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.Chart.RawComponentIdentification
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.Chart.RicciRHSRealizeJet
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.RHS.ChartComponentIdentity
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.CurvatureCoefficientField
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.RHS.Realization.Section
import ReasLib.Geometry.DifferentialGeometry.Analysis.Parabolic.RicciLinearization.CovariantJetDecomposition.OperatorField.Application
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Parametric.PathIntegralFibreNorm
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.TensorHilbert.RicciDeTurck.Remainder.Coefficient.L2JetMoser
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.PrincipalCoefficientBackgroundJetBounds
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.Embedding.Tensor.ContinuousRealization
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.LieHigherOrderCoefficientField
import ReasLib.Geometry.DifferentialGeometry.Analysis.Parabolic.RicciLinearization.MetricPerturbationPath.ChartLieDerivative
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.LieCoefficientApplication
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.LieCorrection.ChartComponents
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.TensorHilbert.DeTurckLie.Coefficient.L2JetBound
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.TensorHilbert.DeTurckLie.FirstOrderTerm.L2JetBound
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.TensorHilbert.DeTurckLie.SecondOrderTerm.L2JetBound
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Jet.Bounds.IteratedCovariantDerivative
import ReasLib.Geometry.DifferentialGeometry.Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.TameEstimates
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section

open MeasureTheory Set Filter Topology Bundle Manifold DifferentialGeometry.Tensor0SBundle
    ContinuousLinearMap
open scoped ENNReal NNReal BigOperators Manifold ContDiff

namespace DifferentialGeometry.Analysis.Spectral

open DifferentialGeometry.TensorMetric
  (riemannianFiberNormSq riemannianFiberNormSq_add_le riemannianFiberNormSq_nonneg)

open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Analysis.Sobolev
    DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Integral.L2

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
  (ricciOrderZeroRiemannCoeff ricciOrderZeroCurvCoeff ricciFirstOrderKoszulCoeff
   unitModel pathIntegralCoeffField linearizedRicciConnectionDifferenceOrder0Coeff linearizedRicciConnectionDifferenceOrder1Coeff
   linearizedRicciSecondOrderFieldLichnerowicz linearizedRicciOrderZeroBaseCoeff
   linearizedRicciOrderZeroCorrectionField linearizedRicciFirstOrderBaseCoeff
   linearizedRicciFirstOrderCorrectionField ricciDeTurckPrincipalCoefficient traceHessianCoeff
   linearizedRicciConnectionDifferenceOrder0Coeff_jointContMDiffOn_smallPerturbationSet linearizedRicciConnectionDifferenceOrder1Coeff_jointContMDiffOn_smallPerturbationSet
   linearizedRicci_secondOrderFieldLichnerowicz_jointSmooth)
open DifferentialGeometry.PDE.DeTurck.RicciLinearization
  (metricPerturbationPathDomain metricPerturbationPathDomain_isOpen Icc_subset_metricPerturbationPathDomain
   linearizedRicciAt ricciTensor_realized_sub_eq_integral_linearizedRicci metricPerturbationPath)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance tensorRSModelNormedAddCommGroup (r s : ℕ) :
    NormedAddCommGroup (TensorRSModel r s ℝ E) :=
  Tensor0SBundle.tensorRSModelNormedAddCommGroup r s

private local instance tensorRSModelNormedSpace (r s : ℕ) :
    NormedSpace ℝ (TensorRSModel r s ℝ E) :=
  Tensor0SBundle.tensorRSModelNormedSpace r s

omit [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M]
    [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
lemma covariantJetCoeffSum_riemannianFiberNormSq_le (g₀ : SmoothRiemannianMetric I M) {r s : ℕ}
    (R L : SmoothCcTensor g₀ r s) (ΛR ΛL : ℝ) (x : M)
    (hR : riemannianFiberNormSq (I := I) (M := M) g₀ r s x (R.toSection x) ≤ ΛR ^ 2)
    (hL : riemannianFiberNormSq (I := I) (M := M) g₀ r s x (L.toSection x) ≤ ΛL ^ 2) :
    riemannianFiberNormSq (I := I) (M := M) g₀ r s x ((R + L).toSection x) ≤
      Real.sqrt (2 * ΛR ^ 2 + 2 * ΛL ^ 2) ^ 2 := by
  have hsqrt : Real.sqrt (2 * ΛR ^ 2 + 2 * ΛL ^ 2) ^ 2 = 2 * ΛR ^ 2 + 2 * ΛL ^ 2 := by
    refine Real.sq_sqrt ?_
    have := riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ r s x (R.toSection x)
    have := riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ r s x (L.toSection x)
    nlinarith [hR, hL]
  rw [hsqrt]
  have hsec : (R + L).toSection x = R.toSection x + L.toSection x := by
    rw [SmoothCcTensor.toSection_add]; rfl
  rw [hsec]
  have hadd := riemannianFiberNormSq_add_le (I := I) (M := M) g₀ r s x
    (R.toSection x) (L.toSection x)
  nlinarith [hadd, hR, hL]

private local instance instCompleteSpaceE_tame : CompleteSpace E :=
  FiniteDimensional.complete ℝ E

private lemma sq_le_two_of_sq_le_add_sq
    {z x y k : ℝ} (hadd : z ^ 2 ≤ (x + y) ^ 2) (hx : x ^ 2 ≤ k) :
    z ^ 2 ≤ 2 * k + 2 * y ^ 2 := by
  nlinarith [sq_nonneg (x - y)]

private lemma sq_le_weighted_three_of_sq_le
    {z x y w : ℝ} (hadd : z ^ 2 ≤ (x + (3 / 2 : ℝ) * y + w) ^ 2) :
    z ^ 2 ≤ 3 * x ^ 2 + 27 / 4 * y ^ 2 + 3 * w ^ 2 := by
  nlinarith [sq_nonneg (x - (3 / 2 : ℝ) * y), sq_nonneg (x - w),
    sq_nonneg ((3 / 2 : ℝ) * y - w)]

private lemma combine_three_component_bounds
    {total z r c zBound rBound₁ rBound₂ cBound₁ cBound₂ : ℝ}
    (htotal : total ≤ 3 * z + 27 / 4 * r + 3 * c)
    (hz : z ≤ zBound) (hr : r ≤ 2 * rBound₁ + 2 * rBound₂)
    (hc : c ≤ 2 * cBound₁ + 2 * cBound₂) :
    total ≤ 3 * zBound + 27 / 2 * (rBound₁ + rBound₂) +
      6 * (cBound₁ + cBound₂) := by
  linarith

private theorem linearizedRicciOrderZeroCorrectionField_perOrder_riemannianFiberNormSq_ballUniform
    (g₀ : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ P : ℕ → ℝ, (∀ i, 0 ≤ P i) ∧
      ∀ (T T' : SmoothCcTensor g₀ 0 2)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀)
        (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
        {δ' : ℝ} (_hδ'_le : δ' ≤ δ₀)
        (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ'),
        (∀ j : ℕ, j ≤ a + 2 → ‖iteratedCovGrad (I := I) g₀ 0 2 j T‖ ≤ R) →
        (∀ j : ℕ, j ≤ a + 2 → ‖iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ≤ R) →
        ∀ (i : ℕ), i ≤ a → ∀ (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 →
          ‖iteratedCovGrad (I := I) g₀ 2 2 i
              (linearizedRicciOrderZeroCorrectionField (I := I) g₀ T T' hδ hδ' s)‖ ^ 2 ≤ P i := by
  classical
  obtain ⟨KR, hKR_nn, hKR⟩ :=
    ricciOrderZeroRiemannCoeff_backgroundDifference_perOrder_l2_ballUniform
      (I := I) (M := M) g₀ a ha_super hR hδ₀
  obtain ⟨KC, hKC_nn, hKC⟩ :=
    ricciOrderZeroCurvCoeff_backgroundDifference_perOrder_l2_ballUniform
      (I := I) (M := M) g₀ a ha_super hR hδ₀
  refine ⟨fun i =>
    3 * (DifferentialGeometry.Analysis.Parabolic.TensorSpectral.correctionFieldTameJetBound
        (I := I) (M := M) g₀ a R δ₀ i * (1 + 2 * ((a : ℝ) + 2) * R ^ 2)) +
      27 / 2 * (KR i +
        ‖iteratedCovGrad (I := I) g₀ 2 2 i
          (DifferentialGeometry.Analysis.Parabolic.TensorSpectral.ricciOrderZeroRiemannCoeff
            (I := I) (M := M) g₀ g₀)‖ ^ 2) +
      6 * (KC i +
        ‖iteratedCovGrad (I := I) g₀ 2 2 i
          (DifferentialGeometry.Analysis.Parabolic.TensorSpectral.ricciOrderZeroCurvCoeff
            (I := I) (M := M) g₀ g₀)‖ ^ 2),
    fun i => ?_, ?_⟩
  · have h1 :=
      DifferentialGeometry.Analysis.Parabolic.TensorSpectral.correctionFieldTameJetBound_nonneg
        (I := I) (M := M) g₀ a R δ₀ i
    have h2 : (0 : ℝ) ≤ 1 + 2 * ((a : ℝ) + 2) * R ^ 2 := by positivity
    have h3 := hKR_nn i
    have h4 := hKC_nn i
    have h5 : (0 : ℝ) ≤
        ‖iteratedCovGrad (I := I) g₀ 2 2 i
          (DifferentialGeometry.Analysis.Parabolic.TensorSpectral.ricciOrderZeroRiemannCoeff
            (I := I) (M := M) g₀ g₀)‖ ^ 2 := sq_nonneg _
    have h6 : (0 : ℝ) ≤
        ‖iteratedCovGrad (I := I) g₀ 2 2 i
          (DifferentialGeometry.Analysis.Parabolic.TensorSpectral.ricciOrderZeroCurvCoeff
            (I := I) (M := M) g₀ g₀)‖ ^ 2 := sq_nonneg _
    have h7 := mul_nonneg h1 h2
    linarith
  · intro T T' δ hδ_le hδ δ' hδ'_le hδ' hTball hT'ball i hi s hs
    obtain ⟨htie, hδP_le, hδP, hPball⟩ :=
      DifferentialGeometry.PDE.DeTurck.RicciLinearization.metricPerturbationPath_bounds
        hδ₀ hδ_le hδ'_le hδ hδ' hTball hT'ball hs
    have hRmDiff := hKR (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
      (DifferentialGeometry.PDE.DeTurck.RicciLinearization.convexPerturbation
        (I := I) g₀ T T' s) hδP_le hδP htie hPball i hi
    have hCvDiff := hKC (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
      (DifferentialGeometry.PDE.DeTurck.RicciLinearization.convexPerturbation
        (I := I) g₀ T T' s) hδP_le hδP htie hPball i hi
    obtain ⟨_, _, hbound, _⟩ :=
      (DifferentialGeometry.Analysis.Parabolic.TensorSpectral.linearizedRicci_correctionFields_spec
        (I := I) g₀ T T' hδ hδ')
    have hjet := ((hbound ha_super hR hδ₀ hδ_le hδ'_le hTball hT'ball).2 i hi s hs).1
    have hwin : ∑ j ∈ Finset.range (i + 2),
        (‖iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2 +
          ‖iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ^ 2) ≤ 2 * ((a : ℝ) + 2) * R ^ 2 := by
      have hterm : ∀ j ∈ Finset.range (i + 2),
          ‖iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2 +
            ‖iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ^ 2 ≤ 2 * R ^ 2 := by
        intro j hj
        have hj_le : j ≤ a + 2 := by
          have hj' := Finset.mem_range.mp hj
          omega
        have h1 : ‖iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2 ≤ R ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (hTball j hj_le) 2
        have h2 : ‖iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ^ 2 ≤ R ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (hT'ball j hj_le) 2
        linarith
      have hsum := Finset.sum_le_card_nsmul (Finset.range (i + 2)) _ (2 * R ^ 2) hterm
      rw [Finset.card_range, nsmul_eq_mul] at hsum
      have hcast : ((i + 2 : ℕ) : ℝ) ≤ (a : ℝ) + 2 := by
        have hia : (i : ℝ) ≤ (a : ℝ) := Nat.cast_le.mpr hi
        push_cast
        linarith
      have h2R : (0 : ℝ) ≤ 2 * R ^ 2 := by positivity
      calc ∑ j ∈ Finset.range (i + 2),
            (‖iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2 +
              ‖iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ^ 2)
          ≤ ((i + 2 : ℕ) : ℝ) * (2 * R ^ 2) := hsum
        _ ≤ ((a : ℝ) + 2) * (2 * R ^ 2) := mul_le_mul_of_nonneg_right hcast h2R
        _ = 2 * ((a : ℝ) + 2) * R ^ 2 := by ring
    have hone : (1 : ℝ) + ∑ j ∈ Finset.range (i + 2),
        (‖iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2 +
          ‖iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ^ 2) ≤
        1 + 2 * ((a : ℝ) + 2) * R ^ 2 := by linarith
    have hK_nn :=
      DifferentialGeometry.Analysis.Parabolic.TensorSpectral.correctionFieldTameJetBound_nonneg
        (I := I) (M := M) g₀ a R δ₀ i
    have hZraw := le_trans hjet (mul_le_mul_of_nonneg_left hone hK_nn)
    set Cf := linearizedRicciOrderZeroCorrectionField g₀ T T' hδ hδ' s with hCf_def
    set Rmf := DifferentialGeometry.Analysis.Parabolic.TensorSpectral.ricciOrderZeroRiemannCoeff
        (I := I) (M := M) g₀ (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) with hRmf_def
    set Cvf := DifferentialGeometry.Analysis.Parabolic.TensorSpectral.ricciOrderZeroCurvCoeff
        (I := I) (M := M) g₀ (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) with hCvf_def
    set Rm0 := DifferentialGeometry.Analysis.Parabolic.TensorSpectral.ricciOrderZeroRiemannCoeff
        (I := I) (M := M) g₀ g₀ with hRm0_def
    set Cv0 := DifferentialGeometry.Analysis.Parabolic.TensorSpectral.ricciOrderZeroCurvCoeff
        (I := I) (M := M) g₀ g₀ with hCv0_def
    have hRm_split : iteratedCovGrad (I := I) g₀ 2 2 i Rmf =
        iteratedCovGrad (I := I) g₀ 2 2 i (Rmf - Rm0) +
          iteratedCovGrad (I := I) g₀ 2 2 i Rm0 := by
      rw [iteratedCovGrad_sub]
      abel
    have hRm_norm : ‖iteratedCovGrad (I := I) g₀ 2 2 i Rmf‖ ≤
        ‖iteratedCovGrad (I := I) g₀ 2 2 i (Rmf - Rm0)‖ +
          ‖iteratedCovGrad (I := I) g₀ 2 2 i Rm0‖ := by
      rw [hRm_split]
      exact norm_add_le _ _
    have hRm_sq : ‖iteratedCovGrad (I := I) g₀ 2 2 i Rmf‖ ^ 2 ≤
        2 * KR i + 2 * ‖iteratedCovGrad (I := I) g₀ 2 2 i Rm0‖ ^ 2 := by
      have hx := pow_le_pow_left₀ (norm_nonneg _) hRm_norm 2
      exact sq_le_two_of_sq_le_add_sq hx hRmDiff
    have hCv_split : iteratedCovGrad (I := I) g₀ 2 2 i Cvf =
        iteratedCovGrad (I := I) g₀ 2 2 i (Cvf - Cv0) +
          iteratedCovGrad (I := I) g₀ 2 2 i Cv0 := by
      rw [iteratedCovGrad_sub]
      abel
    have hCv_norm : ‖iteratedCovGrad (I := I) g₀ 2 2 i Cvf‖ ≤
        ‖iteratedCovGrad (I := I) g₀ 2 2 i (Cvf - Cv0)‖ +
          ‖iteratedCovGrad (I := I) g₀ 2 2 i Cv0‖ := by
      rw [hCv_split]
      exact norm_add_le _ _
    have hCv_sq : ‖iteratedCovGrad (I := I) g₀ 2 2 i Cvf‖ ^ 2 ≤
        2 * KC i + 2 * ‖iteratedCovGrad (I := I) g₀ 2 2 i Cv0‖ ^ 2 := by
      have hx := pow_le_pow_left₀ (norm_nonneg _) hCv_norm 2
      exact sq_le_two_of_sq_le_add_sq hx hCvDiff
    have hsm : iteratedCovGrad (I := I) g₀ 2 2 i ((3 / 2 : ℝ) • Rmf) =
        (3 / 2 : ℝ) • iteratedCovGrad (I := I) g₀ 2 2 i Rmf :=
      DifferentialGeometry.Analysis.Spectral.iteratedCovGrad_smul g₀ 2 2 i (3 / 2 : ℝ) Rmf
    have hCf_split : Cf = Cf + (3 / 2 : ℝ) • Rmf - Cvf - (3 / 2 : ℝ) • Rmf + Cvf := by
      abel
    have hiteratedCovGrad_split : iteratedCovGrad (I := I) g₀ 2 2 i Cf =
        iteratedCovGrad (I := I) g₀ 2 2 i (Cf + (3 / 2 : ℝ) • Rmf - Cvf) -
          (3 / 2 : ℝ) • iteratedCovGrad (I := I) g₀ 2 2 i Rmf +
          iteratedCovGrad (I := I) g₀ 2 2 i Cvf := by
      conv_lhs => rw [hCf_split]
      rw [iteratedCovGrad_add, iteratedCovGrad_sub, hsm]
    have ht3 : ‖(3 / 2 : ℝ) • iteratedCovGrad (I := I) g₀ 2 2 i Rmf‖ =
        (3 / 2 : ℝ) * ‖iteratedCovGrad (I := I) g₀ 2 2 i Rmf‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2)]
    have htri : ‖iteratedCovGrad (I := I) g₀ 2 2 i Cf‖ ≤
        ‖iteratedCovGrad (I := I) g₀ 2 2 i (Cf + (3 / 2 : ℝ) • Rmf - Cvf)‖ +
          (3 / 2 : ℝ) * ‖iteratedCovGrad (I := I) g₀ 2 2 i Rmf‖ +
          ‖iteratedCovGrad (I := I) g₀ 2 2 i Cvf‖ := by
      rw [hiteratedCovGrad_split]
      have ht1 := norm_add_le
        (iteratedCovGrad (I := I) g₀ 2 2 i (Cf + (3 / 2 : ℝ) • Rmf - Cvf) -
          (3 / 2 : ℝ) • iteratedCovGrad (I := I) g₀ 2 2 i Rmf)
        (iteratedCovGrad (I := I) g₀ 2 2 i Cvf)
      have ht2 := norm_sub_le
        (iteratedCovGrad (I := I) g₀ 2 2 i (Cf + (3 / 2 : ℝ) • Rmf - Cvf))
        ((3 / 2 : ℝ) • iteratedCovGrad (I := I) g₀ 2 2 i Rmf)
      linarith [ht1, ht2, ht3.le, ht3.ge]
    have hx2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hxsq : ‖iteratedCovGrad (I := I) g₀ 2 2 i Cf‖ ^ 2 ≤
        3 * ‖iteratedCovGrad (I := I) g₀ 2 2 i (Cf + (3 / 2 : ℝ) • Rmf - Cvf)‖ ^ 2 +
          27 / 4 * ‖iteratedCovGrad (I := I) g₀ 2 2 i Rmf‖ ^ 2 +
          3 * ‖iteratedCovGrad (I := I) g₀ 2 2 i Cvf‖ ^ 2 := by
      exact sq_le_weighted_three_of_sq_le hx2
    exact combine_three_component_bounds hxsq hZraw hRm_sq hCv_sq

private theorem linearizedRicciFirstOrderCorrectionField_perOrder_riemannianFiberNormSq_ballUniform
    (g₀ : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ P : ℕ → ℝ, (∀ i, 0 ≤ P i) ∧
      ∀ (T T' : SmoothCcTensor g₀ 0 2)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀)
        (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
        {δ' : ℝ} (_hδ'_le : δ' ≤ δ₀)
        (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ'),
        (∀ j : ℕ, j ≤ a + 2 → ‖iteratedCovGrad (I := I) g₀ 0 2 j T‖ ≤ R) →
        (∀ j : ℕ, j ≤ a + 2 → ‖iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ≤ R) →
        ∀ (i : ℕ), i ≤ a → ∀ (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 →
          ‖iteratedCovGrad (I := I) g₀ 3 2 i
              (linearizedRicciFirstOrderCorrectionField (I := I) g₀ T T' hδ hδ' s)‖ ^ 2 ≤ P i := by
  classical
  refine ⟨fun i =>
    DifferentialGeometry.Analysis.Parabolic.TensorSpectral.correctionFieldTameJetBound
        (I := I) (M := M) g₀ a R δ₀ i * (1 + 2 * ((a : ℝ) + 2) * R ^ 2),
    fun i =>
      mul_nonneg
        (DifferentialGeometry.Analysis.Parabolic.TensorSpectral.correctionFieldTameJetBound_nonneg
          (I := I) (M := M) g₀ a R δ₀ i)
        (by positivity), ?_⟩
  intro T T' δ hδ_le hδ δ' hδ'_le hδ' hTball hT'ball i hi s hs
  obtain ⟨_, _, hbound, _⟩ :=
    (DifferentialGeometry.Analysis.Parabolic.TensorSpectral.linearizedRicci_correctionFields_spec
      (I := I) g₀ T T' hδ hδ')
  have hjet := ((hbound ha_super hR hδ₀ hδ_le hδ'_le hTball hT'ball).2 i hi s hs).2
  have hwin : ∑ j ∈ Finset.range (i + 2),
      (‖iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2 +
        ‖iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ^ 2) ≤ 2 * ((a : ℝ) + 2) * R ^ 2 := by
    have hterm : ∀ j ∈ Finset.range (i + 2),
        ‖iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2 +
          ‖iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ^ 2 ≤ 2 * R ^ 2 := by
      intro j hj
      have hj_le : j ≤ a + 2 := by
        have hj' := Finset.mem_range.mp hj
        omega
      have h1 : ‖iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2 ≤ R ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hTball j hj_le) 2
      have h2 : ‖iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ^ 2 ≤ R ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hT'ball j hj_le) 2
      linarith
    have hsum := Finset.sum_le_card_nsmul (Finset.range (i + 2)) _ (2 * R ^ 2) hterm
    rw [Finset.card_range, nsmul_eq_mul] at hsum
    have hcast : ((i + 2 : ℕ) : ℝ) ≤ (a : ℝ) + 2 := by
      have hia : (i : ℝ) ≤ (a : ℝ) := Nat.cast_le.mpr hi
      push_cast
      linarith
    have h2R : (0 : ℝ) ≤ 2 * R ^ 2 := by positivity
    calc ∑ j ∈ Finset.range (i + 2),
          (‖iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2 +
            ‖iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ^ 2)
        ≤ ((i + 2 : ℕ) : ℝ) * (2 * R ^ 2) := hsum
      _ ≤ ((a : ℝ) + 2) * (2 * R ^ 2) := mul_le_mul_of_nonneg_right hcast h2R
      _ = 2 * ((a : ℝ) + 2) * R ^ 2 := by ring
  have hone : (1 : ℝ) + ∑ j ∈ Finset.range (i + 2),
      (‖iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2 +
        ‖iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ^ 2) ≤
      1 + 2 * ((a : ℝ) + 2) * R ^ 2 := by linarith
  have hK_nn :=
    DifferentialGeometry.Analysis.Parabolic.TensorSpectral.correctionFieldTameJetBound_nonneg
      (I := I) (M := M) g₀ a R δ₀ i
  exact le_trans hjet (mul_le_mul_of_nonneg_left hone hK_nn)

omit [CompactSpace M] in
omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma normSq_iteratedCovGrad_add_le_tame
    (g₀ : SmoothRiemannianMetric I M) (r s i : ℕ)
    (A B : SmoothCcTensor g₀ r s) (PA PB : ℝ)
    (hA : ‖iteratedCovGrad (I := I) g₀ r s i A‖ ^ 2 ≤ PA)
    (hB : ‖iteratedCovGrad (I := I) g₀ r s i B‖ ^ 2 ≤ PB) :
    ‖iteratedCovGrad (I := I) g₀ r s i (A + B)‖ ^ 2 ≤ 2 * PA + 2 * PB := by
  rw [iteratedCovGrad_add]
  exact (norm_add_sq_le_norm_sq_add_norm_sq _ _).trans
    (add_le_add (mul_le_mul_of_nonneg_left hA (by norm_num)) (mul_le_mul_of_nonneg_left hB (by norm_num)))

private theorem linearizedRicciCovariantTerm_concreteField_perOrder_riemannianFiberNormSq_ballUniform
    (g₀ : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ P : ℕ → ℝ, (∀ i, 0 ≤ P i) ∧
      ∀ (T T' : SmoothCcTensor g₀ 0 2)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀)
        (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
        {δ' : ℝ} (_hδ'_le : δ' ≤ δ₀)
        (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ'),
        (∀ j : ℕ, j ≤ a + 2 → ‖iteratedCovGrad (I := I) g₀ 0 2 j T‖ ≤ R) →
        (∀ j : ℕ, j ≤ a + 2 → ‖iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ≤ R) →
        ∀ (i : ℕ), i ≤ a → ∀ (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 →
          ‖iteratedCovGrad (I := I) g₀ 2 2 i
              (linearizedRicciConnectionDifferenceOrder0Coeff (I := I) g₀ T T' hδ hδ' s)‖ ^ 2 ≤ P i ∧
          ‖iteratedCovGrad (I := I) g₀ 3 2 i
              (linearizedRicciConnectionDifferenceOrder1Coeff (I := I) g₀ T T' hδ hδ' s)‖ ^ 2 ≤ P i ∧
          ‖iteratedCovGrad (I := I) g₀ 4 2 i
              (linearizedRicciSecondOrderFieldLichnerowicz (I := I) g₀ T T' hδ hδ' s)‖ ^ 2 ≤ P i := by
  classical
  obtain ⟨P0b, hP0b_nn, hP0b⟩ :=
    metricCoefficient_path_l2_of_ballUniform g₀
      (fun g₁ => ricciOrderZeroRiemannCoeff g₀ g₁ - ricciOrderZeroCurvCoeff g₀ g₁) hδ₀
      (ricciOrderZeroBaseCoeff_perOrder_l2_ballUniform g₀ a ha_super hR hδ₀)
  obtain ⟨P0c, hP0c_nn, hP0c⟩ :=
    linearizedRicciOrderZeroCorrectionField_perOrder_riemannianFiberNormSq_ballUniform (I := I) g₀ a ha_super hR hδ₀
  obtain ⟨P1b, hP1b_nn, hP1b⟩ :=
    metricCoefficient_path_l2_of_ballUniform g₀ (ricciFirstOrderKoszulCoeff g₀) hδ₀
      (ricciFirstOrderKoszulCoeff_perOrder_l2_ballUniform g₀ a ha_super hR hδ₀)
  obtain ⟨P1c, hP1c_nn, hP1c⟩ :=
    linearizedRicciFirstOrderCorrectionField_perOrder_riemannianFiberNormSq_ballUniform (I := I) g₀ a ha_super hR hδ₀
  obtain ⟨Pp, hPp_nn, hPp⟩ :=
    metricCoefficient_path_l2_ballUniform g₀ (ricciDeTurckPrincipalCoefficient g₀) (by positivity)
      (DifferentialGeometry.Analysis.Parabolic.TensorSpectral.ricci_riemannianFiberNormSq_le g₀)
      a ha_super hR hδ₀
  obtain ⟨Ph, hPh_nn, hPh⟩ :=
    metricCoefficient_path_l2_ballUniform g₀ (traceHessianCoeff g₀) (by positivity)
      (traceHessianCoeff_sub_riemannianFiberNormSq_le g₀) a ha_super hR hδ₀
  refine ⟨fun i => max (2 * P0b i + 2 * P0c i)
      (max (2 * P1b i + 2 * P1c i) (2 * Pp i + 2 * (1 / 2 : ℝ) ^ 2 * Ph i)), ?_, ?_⟩
  · intro i
    refine le_max_of_le_left ?_
    nlinarith [hP0b_nn i, hP0c_nn i]
  · intro T T' δ hδ_le hδ δ' hδ'_le hδ' hTball hT'ball i hi s hs
    have hb0 := hP0b T T' hδ_le hδ hδ'_le hδ' hTball hT'ball i hi s hs
    have hc0 := hP0c T T' hδ_le hδ hδ'_le hδ' hTball hT'ball i hi s hs
    have hb1 := hP1b T T' hδ_le hδ hδ'_le hδ' hTball hT'ball i hi s hs
    have hc1 := hP1c T T' hδ_le hδ hδ'_le hδ' hTball hT'ball i hi s hs
    have hp := hPp T T' hδ_le hδ hδ'_le hδ' hTball hT'ball i hi s hs
    have hh := hPh T T' hδ_le hδ hδ'_le hδ' hTball hT'ball i hi s hs
    refine ⟨?_, ?_, ?_⟩
    · rw [DifferentialGeometry.Analysis.Parabolic.TensorSpectral.linearizedRicciConnectionDifferenceOrder0Coeff_eq_base_add_sub]
      exact (normSq_iteratedCovGrad_add_le_tame (I := I) g₀ 2 2 i
        (linearizedRicciOrderZeroBaseCoeff (I := I) g₀ T T' hδ hδ' s)
        (linearizedRicciOrderZeroCorrectionField (I := I) g₀ T T' hδ hδ' s) (P0b i) (P0c i) hb0 hc0).trans
        (le_max_left _ _)
    · rw [DifferentialGeometry.Analysis.Parabolic.TensorSpectral.linearizedRicciConnectionDifferenceOrder1Coeff_eq_base_add_sub]
      refine (normSq_iteratedCovGrad_add_le_tame (I := I) g₀ 3 2 i
        (linearizedRicciFirstOrderBaseCoeff (I := I) g₀ T T' hδ hδ' s)
        (linearizedRicciFirstOrderCorrectionField (I := I) g₀ T T' hδ hδ' s) (P1b i) (P1c i) hb1 hc1).trans ?_
      exact le_max_of_le_right (le_max_left _ _)
    · rw [linearizedRicciSecondOrderFieldLichnerowicz, iteratedCovGrad_sub,
        DifferentialGeometry.Analysis.Spectral.iteratedCovGrad_smul, sub_eq_add_neg]
      refine le_max_of_le_right (le_max_of_le_right ?_)
      refine (norm_add_sq_le_norm_sq_add_norm_sq _ _).trans ?_
      rw [norm_neg, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ← mul_assoc]
      exact add_le_add (mul_le_mul_of_nonneg_left hp (by norm_num))
        (mul_le_mul_of_nonneg_left hh (by positivity))

theorem linearizedRicciCovariantTerm_concreteField_jetL2_ballUniform
    (g₀ : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ (T T' : SmoothCcTensor g₀ 0 2)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀)
        (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
        {δ' : ℝ} (_hδ'_le : δ' ≤ δ₀)
        (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ'),
        (∀ j : ℕ, j ≤ a + 2 → ‖iteratedCovGrad (I := I) g₀ 0 2 j T‖ ≤ R) →
        (∀ j : ℕ, j ≤ a + 2 → ‖iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ≤ R) →
        (∀ s ∈ Set.Icc (0 : ℝ) 1,
          (∑ i ∈ Finset.range (a + 1),
            ‖iteratedCovGrad (I := I) g₀ 2 2 i
              (linearizedRicciConnectionDifferenceOrder0Coeff (I := I) g₀ T T' hδ hδ' s)‖ ^ 2) ≤ B ^ 2) ∧
        (∀ s ∈ Set.Icc (0 : ℝ) 1,
          (∑ i ∈ Finset.range (a + 1),
            ‖iteratedCovGrad (I := I) g₀ 3 2 i
              (linearizedRicciConnectionDifferenceOrder1Coeff (I := I) g₀ T T' hδ hδ' s)‖ ^ 2) ≤ B ^ 2) ∧
        (∀ s ∈ Set.Icc (0 : ℝ) 1,
          (∑ i ∈ Finset.range (a + 1),
            ‖iteratedCovGrad (I := I) g₀ 4 2 i
              (linearizedRicciSecondOrderFieldLichnerowicz (I := I) g₀ T T' hδ hδ' s)‖ ^ 2) ≤ B ^ 2) := by
  classical
  obtain ⟨P, hP_nn, hP⟩ :=
    linearizedRicciCovariantTerm_concreteField_perOrder_riemannianFiberNormSq_ballUniform (I := I) g₀ a ha_super hR hδ₀
  set Psum : ℝ := ∑ i ∈ Finset.range (a + 1), P i with hPsum_def
  have hPsum_nn : 0 ≤ Psum := Finset.sum_nonneg (fun i _ => hP_nn i)
  refine ⟨Real.sqrt Psum, Real.sqrt_nonneg _, ?_⟩
  intro T T' δ hδ_le hδ δ' hδ'_le hδ' hTball hT'ball
  have hB_sq : Real.sqrt Psum ^ 2 = Psum := Real.sq_sqrt hPsum_nn
  have hkey : ∀ (r : ℕ) (Φ : ℝ → SmoothCcTensor g₀ r 2)
      (s : ℝ),
      (∀ (i : ℕ), i ∈ Finset.range (a + 1) →
        ‖iteratedCovGrad (I := I) g₀ r 2 i (Φ s)‖ ^ 2 ≤ P i) →
      (∑ i ∈ Finset.range (a + 1),
        ‖iteratedCovGrad (I := I) g₀ r 2 i (Φ s)‖ ^ 2) ≤ Real.sqrt Psum ^ 2 := by
    intro r Φ s hbound
    rw [hB_sq]
    calc ∑ i ∈ Finset.range (a + 1), ‖iteratedCovGrad (I := I) g₀ r 2 i (Φ s)‖ ^ 2
        ≤ ∑ i ∈ Finset.range (a + 1), P i := Finset.sum_le_sum hbound
      _ = Psum := hPsum_def.symm
  refine ⟨?_, ?_, ?_⟩
  · intro s hs
    exact hkey 2 (linearizedRicciConnectionDifferenceOrder0Coeff (I := I) g₀ T T' hδ hδ') s
      (fun i hi => (hP T T' hδ_le hδ hδ'_le hδ' hTball hT'ball i
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) s hs).1)
  · intro s hs
    exact hkey 3 (linearizedRicciConnectionDifferenceOrder1Coeff (I := I) g₀ T T' hδ hδ') s
      (fun i hi => (hP T T' hδ_le hδ hδ'_le hδ' hTball hT'ball i
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) s hs).2.1)
  · intro s hs
    exact hkey 4 (linearizedRicciSecondOrderFieldLichnerowicz (I := I) g₀ T T' hδ hδ') s
      (fun i hi => (hP T T' hδ_le hδ hδ'_le hδ' hTball hT'ball i
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) s hs).2.2)

theorem exists_ricciCovariantTerm_covariantJet_coeffFields_ballUniform
    (g₀ : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ ΛC B : ℝ, 0 ≤ ΛC ∧ 0 ≤ B ∧
      ∀ (T T' : SmoothCcTensor g₀ 0 2)
        {δ : ℝ} (hδ_le : δ ≤ δ₀)
        (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
        {δ' : ℝ} (hδ'_le : δ' ≤ δ₀)
        (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ')
        (_hTsymm : ∀ (x : M) (v w : TangentSpace I x),
          smoothCcTensorBilinForm (I := I) g₀ T x v w = smoothCcTensorBilinForm (I := I) g₀ T x w v)
        (_hT'symm : ∀ (x : M) (v w : TangentSpace I x),
          smoothCcTensorBilinForm (I := I) g₀ T' x v w = smoothCcTensorBilinForm (I := I) g₀ T' x w
            v),
        (∀ j : ℕ, j ≤ a + 2 → ‖iteratedCovGrad (I := I) g₀ 0 2 j T‖ ≤ R) →
        (∀ j : ℕ, j ≤ a + 2 → ‖iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ≤ R) →
        ∃ (Φ₀ : ℝ → SmoothCcTensor g₀ 2 2) (Φ₁ : ℝ → SmoothCcTensor g₀ 3 2)
          (Φ₂ : ℝ → SmoothCcTensor g₀ 4 2),
          JointlySmoothCcTensorFamily g₀ 2 2 (metricPerturbationPathDomain δ δ') Φ₀ ∧
          JointlySmoothCcTensorFamily g₀ 3 2 (metricPerturbationPathDomain δ δ') Φ₁ ∧
          JointlySmoothCcTensorFamily g₀ 4 2 (metricPerturbationPathDomain δ δ') Φ₂ ∧
          (∀ (s : ℝ), s ∈ Set.Ioo (0 : ℝ) 1 →
            ∀ (x : M) (v : Fin 2 → TangentSpace I x),
              linearizedRicciAt (I := I) g₀ T T'
                  (lt_of_le_of_lt hδ_le hδ₀) hδ (lt_of_le_of_lt hδ'_le hδ₀) hδ'
                  x (v 0) (v 1) s =
                unitModel (I := I) (M := M) g₀ 2
                  (operatorFieldApply (I := I) (M := M) g₀ 2 2 (Φ₀ s)
                      (iteratedCovGrad (I := I) g₀ 0 2 0 (T - T'))
                    + operatorFieldApply (I := I) (M := M) g₀ 3 2 (Φ₁ s)
                      (iteratedCovGrad (I := I) g₀ 0 2 1 (T - T'))
                    + operatorFieldApply (I := I) (M := M) g₀ 4 2 (Φ₂ s)
                      (iteratedCovGrad (I := I) g₀ 0 2 2 (T - T'))) x v) ∧
          (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x : M,
            Real.sqrt (riemannianFiberNormSq (I := I) (M := M) g₀ 2 2 x ((Φ₀ s).toSection x)) ≤ ΛC)
              ∧
          (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x : M,
            Real.sqrt (riemannianFiberNormSq (I := I) (M := M) g₀ 3 2 x ((Φ₁ s).toSection x)) ≤ ΛC)
              ∧
          (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x : M,
            Real.sqrt (riemannianFiberNormSq (I := I) (M := M) g₀ 4 2 x ((Φ₂ s).toSection x)) ≤ ΛC)
              ∧
          (∀ s ∈ Set.Icc (0 : ℝ) 1,
            (∑ i ∈ Finset.range (a + 1), ‖iteratedCovGrad (I := I) g₀ 2 2 i (Φ₀ s)‖ ^ 2) ≤ B ^ 2) ∧
          (∀ s ∈ Set.Icc (0 : ℝ) 1,
            (∑ i ∈ Finset.range (a + 1), ‖iteratedCovGrad (I := I) g₀ 3 2 i (Φ₁ s)‖ ^ 2) ≤ B ^ 2) ∧
          (∀ s ∈ Set.Icc (0 : ℝ) 1,
            (∑ i ∈ Finset.range (a + 1), ‖iteratedCovGrad (I := I) g₀ 4 2 i (Φ₂ s)‖ ^ 2) ≤ B ^
              2) := by
  classical
  obtain ⟨ΛC, hΛC_nn, hC0⟩ :=
    DifferentialGeometry.Analysis.Parabolic.TensorSpectral.ricciCovariantTermFields_concrete_lichnerowicz_uniform_riemannianFiberNormSq_ballUniform (I := I) (M := M) g₀ a ha_super hR hδ₀
  obtain ⟨B, hB_nn, hJet⟩ :=
    linearizedRicciCovariantTerm_concreteField_jetL2_ballUniform (I := I) g₀ a ha_super hR hδ₀
  refine ⟨ΛC, B, hΛC_nn, hB_nn, ?_⟩
  intro T T' δ hδ_le hδ δ' hδ'_le hδ' hTsymm hT'symm hTball hT'ball
  set Φ₀ : ℝ → SmoothCcTensor g₀ 2 2 := linearizedRicciConnectionDifferenceOrder0Coeff (I := I) g₀ T T' hδ hδ'
  set Φ₁ : ℝ → SmoothCcTensor g₀ 3 2 := linearizedRicciConnectionDifferenceOrder1Coeff (I := I) g₀ T T' hδ hδ'
  set Φ₂ : ℝ → SmoothCcTensor g₀ 4 2 :=
    linearizedRicciSecondOrderFieldLichnerowicz (I := I) g₀ T T' hδ hδ'
  have hδ_lt : δ < 1 := lt_of_le_of_lt hδ_le hδ₀
  have hδ'_lt : δ' < 1 := lt_of_le_of_lt hδ'_le hδ₀
  obtain ⟨hJet0, hJet1, hJet2⟩ := hJet T T' hδ_le hδ hδ'_le hδ' hTball hT'ball
  refine ⟨Φ₀, Φ₁, Φ₂, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact linearizedRicciConnectionDifferenceOrder0Coeff_jointContMDiffOn_smallPerturbationSet (I := I) g₀ T T' hδ hδ'
  · exact linearizedRicciConnectionDifferenceOrder1Coeff_jointContMDiffOn_smallPerturbationSet (I := I) g₀ T T' hδ hδ'
  · exact linearizedRicci_secondOrderFieldLichnerowicz_jointSmooth (I := I) g₀ T T' hδ hδ'
  · intro s hs x v
    exact DifferentialGeometry.Analysis.Parabolic.TensorSpectral.linearizedRicciAt_eq_covariantJet_connectionDifferenceCoeff
      g₀ T T' hTsymm hT'symm hδ_lt hδ hδ'_lt hδ' s hs x v
  · intro s hs x
    have h := hC0 T T' hδ_le hδ hδ'_le hδ' hTball hT'ball s hs x
    exact h.1
  · intro s hs x
    have h := hC0 T T' hδ_le hδ hδ'_le hδ' hTball hT'ball s hs x
    exact h.2.1
  · intro s hs x
    have h := hC0 T T' hδ_le hδ hδ'_le hδ' hTball hT'ball s hs x
    exact h.2.2
  · exact hJet0
  · exact hJet1
  · exact hJet2

theorem deTurckRicciCovariantTerm_operatorFieldApplication_graded_jetL2_ballUniform
    (g₀ : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ ΛR ΓR : ℝ, 0 ≤ ΛR ∧ 0 ≤ ΓR ∧
      ∀ (T T' : SmoothCcTensor g₀ 0 2)
        {δ : ℝ} (hδ_le : δ ≤ δ₀)
        (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
        {δ' : ℝ} (hδ'_le : δ' ≤ δ₀)
        (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ')
        (_hTsymm : ∀ (x : M) (v w : TangentSpace I x),
          smoothCcTensorBilinForm (I := I) g₀ T x v w = smoothCcTensorBilinForm (I := I) g₀ T x w v)
        (_hT'symm : ∀ (x : M) (v w : TangentSpace I x),
          smoothCcTensorBilinForm (I := I) g₀ T' x v w = smoothCcTensorBilinForm (I := I) g₀ T' x w
            v),
        (∀ j : ℕ, j ≤ a + 2 → ‖iteratedCovGrad (I := I) g₀ 0 2 j T‖ ≤ R) →
        (∀ j : ℕ, j ≤ a + 2 → ‖iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ≤ R) →
        ∃ (R₀ : SmoothCcTensor g₀ 2 2) (R₁ : SmoothCcTensor g₀ 3 2) (R₂ : SmoothCcTensor g₀ 4 2),
          (∀ (x : M) (v : Fin 2 → TangentSpace I x),
            (-2 : ℝ) •
                (ricciTensor (I := I)
                    (tensorSectionRealizeMetric (I := I) g₀ T (lt_of_le_of_lt hδ_le hδ₀) hδ) x (v 0)
                      (v 1)
                  - ricciTensor (I := I)
                    (tensorSectionRealizeMetric (I := I) g₀ T' (lt_of_le_of_lt hδ'_le hδ₀) hδ') x
                      (v 0) (v 1)) =
            unitModel (I := I) (M := M) g₀ 2
              (operatorFieldApply (I := I) (M := M) g₀ 2 2 R₀
                (iteratedCovGrad (I := I) g₀ 0 2 0 (T - T')) +
                operatorFieldApply (I := I) (M := M) g₀ 3 2 R₁
                  (iteratedCovGrad (I := I) g₀ 0 2 1 (T - T')) +
                operatorFieldApply (I := I) (M := M) g₀ 4 2 R₂
                  (iteratedCovGrad (I := I) g₀ 0 2 2 (T - T'))) x v) ∧
          (∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ 2 2 x (R₀.toSection x) ≤ ΛR ^ 2) ∧
          (∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ 3 2 x (R₁.toSection x) ≤ ΛR ^ 2) ∧
          (∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ 4 2 x (R₂.toSection x) ≤ ΛR ^ 2) ∧
          (∑ i ∈ Finset.range (a + 1), ‖iteratedCovGrad (I := I) g₀ 2 2 i R₀‖ ^ 2) ≤ ΓR ^ 2 ∧
          (∑ i ∈ Finset.range (a + 1), ‖iteratedCovGrad (I := I) g₀ 3 2 i R₁‖ ^ 2) ≤ ΓR ^ 2 ∧
          (∑ i ∈ Finset.range (a + 1), ‖iteratedCovGrad (I := I) g₀ 4 2 i R₂‖ ^ 2) ≤ ΓR ^ 2 := by
  classical
  obtain ⟨ΛR, B, hΛR_nn, hB_nn, hbrick⟩ :=
    exists_ricciCovariantTerm_covariantJet_coeffFields_ballUniform (I := I) g₀ a ha_super hR hδ₀
  refine ⟨2 * ΛR, 2 * B, by positivity, by positivity, ?_⟩
  intro T T' δ hδ_le hδ δ' hδ'_le hδ' hTsymm hT'symm hTball hT'ball
  obtain ⟨Φ₀, Φ₁, Φ₂, hj0, hj1, hj2, hid, hb0, hb1, hb2, hjet0, hjet1, hjet2⟩ :=
    hbrick T T' hδ_le hδ hδ'_le hδ' hTsymm hT'symm hTball hT'ball
  have hδ_lt : δ < 1 := lt_of_le_of_lt hδ_le hδ₀
  have hδ'_lt : δ' < 1 := lt_of_le_of_lt hδ'_le hδ₀
  have hSI : Set.uIcc (0 : ℝ) 1 ⊆ metricPerturbationPathDomain δ δ' := by
    rw [Set.uIcc_of_le zero_le_one]
    exact Icc_subset_metricPerturbationPathDomain hδ_lt hδ'_lt
  have hSopen : IsOpen (metricPerturbationPathDomain δ δ') := metricPerturbationPathDomain_isOpen
  set P₀ : SmoothCcTensor g₀ 2 2 :=
    pathIntegralCoeffField (I := I) (M := M) g₀ 2 2 Φ₀
      (metricPerturbationPathDomain δ δ') hSopen hSI hj0 with hP₀
  set P₁ : SmoothCcTensor g₀ 3 2 :=
    pathIntegralCoeffField (I := I) (M := M) g₀ 3 2 Φ₁
      (metricPerturbationPathDomain δ δ') hSopen hSI hj1 with hP₁
  set P₂ : SmoothCcTensor g₀ 4 2 :=
    pathIntegralCoeffField (I := I) (M := M) g₀ 4 2 Φ₂
      (metricPerturbationPathDomain δ δ') hSopen hSI hj2 with hP₂
  have havg {r : ℕ} (Φ : ℝ → SmoothCcTensor g₀ r 2)
      (hj : JointlySmoothCcTensorFamily g₀ r 2 (metricPerturbationPathDomain δ δ') Φ)
      (hb : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : M,
        Real.sqrt (riemannianFiberNormSq g₀ r 2 x ((Φ t).toSection x)) ≤ ΛR)
      (hJ : ∀ t ∈ Icc (0 : ℝ) 1, covariantJetNormSq g₀ a (Φ t) ≤ B ^ 2) :
      let P := (-2 : ℝ) • pathIntegralCoeffField g₀ r 2 Φ _ hSopen hSI hj
      (∀ x, riemannianFiberNormSq g₀ r 2 x (P.toSection x) ≤ (2 * ΛR) ^ 2) ∧
        covariantJetNormSq g₀ a P ≤ (2 * B) ^ 2 := by
    dsimp only
    constructor
    · intro x
      have h := riemannianFiberNormSq_pathIntegralCoeffField_le_sq
        g₀ r 2 Φ _ hSopen hSI hj x ΛR (fun t ht => hb t ht x)
      rw [SmoothCcTensor.toSection_smul, ContMDiffSection.coe_smul, Pi.smul_apply,
        DifferentialGeometry.TensorMetric.riemannianFiberNormSq_smul, neg_sq, mul_pow]
      exact mul_le_mul_of_nonneg_left h (sq_nonneg _)
    · rw [covariantJetNormSq_smul, neg_sq, mul_pow]
      exact mul_le_mul_of_nonneg_left
        (pathIntegralCoeffField_jetL2_le g₀ r 2 (Finset.range (a + 1)) Φ _ hSopen hSI hj hJ)
        (sq_nonneg _)
  obtain ⟨hs₀, hj₀⟩ := havg Φ₀ hj0 hb0 hjet0
  obtain ⟨hs₁, hj₁⟩ := havg Φ₁ hj1 hb1 hjet1
  obtain ⟨hs₂, hj₂⟩ := havg Φ₂ hj2 hb2 hjet2
  refine ⟨(-2 : ℝ) • P₀, (-2 : ℝ) • P₁, (-2 : ℝ) • P₂, ?_, hs₀, hs₁, hs₂, hj₀, hj₁, hj₂⟩
  intro x v
  set W₀ : SmoothCcTensor g₀ 0 2 := iteratedCovGrad (I := I) g₀ 0 2 0 (T - T') with hW₀
  set W₁ : SmoothCcTensor g₀ 0 3 := iteratedCovGrad (I := I) g₀ 0 2 1 (T - T') with hW₁
  set W₂ : SmoothCcTensor g₀ 0 4 := iteratedCovGrad (I := I) g₀ 0 2 2 (T - T') with hW₂
  have hRic :=
    ricciTensor_realized_sub_eq_integral_linearizedRicci (I := I) g₀ T T'
      hδ_lt hδ hδ'_lt hδ' x (v 0) (v 1)
  have hPidentity :
      ricciTensor (I := I) (tensorSectionRealizeMetric (I := I) g₀ T hδ_lt hδ) x (v 0) (v 1) -
          ricciTensor (I := I) (tensorSectionRealizeMetric (I := I) g₀ T' hδ'_lt hδ') x (v 0)
            (v 1) =
        unitModel (I := I) (M := M) g₀ 2
          (operatorFieldApply (I := I) (M := M) g₀ 2 2 P₀ W₀
            + operatorFieldApply (I := I) (M := M) g₀ 3 2 P₁ W₁
            + operatorFieldApply (I := I) (M := M) g₀ 4 2 P₂ W₂) x v := by
    rw [hRic]
    exact integral_eq_unitModel_pathIntegralCoeffField_three g₀ W₀ W₁ W₂
      hSopen hSI hj0 hj1 hj2 x v (fun t ht => hid t ht x v)
  rw [hPidentity, operatorFieldApplication_smul_left, operatorFieldApplication_smul_left,
    operatorFieldApplication_smul_left, ← smul_add, ← smul_add,
    DifferentialGeometry.Analysis.Parabolic.TensorSpectral.unitModel_smul]
  rfl

end DifferentialGeometry.Analysis.Spectral

end
