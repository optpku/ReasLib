/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.TensorHilbert.MetricPerturbation.TensorSymmetrizationNorm
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.CurvatureCoefficientDifferenceJetTower.Residual.TameWindow
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.CurvatureCoefficientDifferenceJetTower.Residual.AllOrders
import ReasLib.Geometry.DifferentialGeometry.Analysis.Parabolic.RicciLinearization.CovariantJetDecomposition.OperatorField.Application
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.TensorHilbert.RicciDeTurck.Remainder.Coefficient.PerOrderEnvelopes
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.TensorHilbert.RicciDeTurck.Remainder.CovariantOrderTerms.OrderOneKoszulTameEnvelope
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.TensorHilbert.RicciDeTurck.Remainder.CovariantOrderTerms.OrderZeroCurvatureDifferenceJetBound
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.PrincipalCometric.Extraction
import ReasLib.Geometry.DifferentialGeometry.Analysis.Parabolic.RicciLinearization.CovariantJetDecomposition.KoszulTopOrder
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.CurvatureCoefficientDifferenceJetTower.Residual.RadiusFreeIntegral

open DifferentialGeometry.TensorMetric
  (riemannianFiberNormSq riemannianFiberNormSq_add_le riemannianFiberNormSq_eq_tensorInnerPointwise
    riemannianFiberNormSq_nonneg riemannianFiberNormSq_sum_le_card_mul riemannianFiberNormSq_zero
    tensorInnerPointwise_smul_left tensorInnerPointwise_smul_right)
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Geometry.Curvature

noncomputable section

open DifferentialGeometry.PDE.DeTurck.RicciLinearization
  (metricPerturbationPath_bounds iteratedCovGrad_convexPerturbation_norm_sq_le)

open MeasureTheory Set Filter Topology Bundle Manifold DifferentialGeometry.Tensor0SBundle
    ContinuousLinearMap
open scoped ENNReal NNReal BigOperators Manifold ContDiff

namespace DifferentialGeometry.Analysis.Sobolev

open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Analysis.Sobolev
    DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
  (linearizedRicciOrderZeroBaseCoeff linearizedRicciFirstOrderBaseCoeff
    ricciOrderZeroRiemannCoeff ricciOrderZeroCurvCoeff ricciFirstOrderKoszulCoeff raisedKoszul)
open DifferentialGeometry.Analysis.Spectral.DeTurck
open DifferentialGeometry.PDE.DeTurck.RicciLinearization (metricPerturbationPath)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

open DifferentialGeometry.PDE.DeTurck.RicciLinearization
  (convexPerturbation convexPerturbation_gFibreOpBound metricPerturbationPath_inner_of_mem
    Icc_subset_metricPerturbationPathDomain) in
theorem linearizedRicciOrderZeroBaseCoeff_metricPerturbationPath_jetL2_perOrder_tameEnvelope
    (g₀ : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ K : ℕ → ℝ, (∀ i, 0 ≤ K i) ∧
      ∀ (T T' : SmoothCcTensor g₀ 0 2)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀)
        (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
        {δ' : ℝ} (_hδ'_le : δ' ≤ δ₀)
        (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ'),
        (∀ j : ℕ, j ≤ a + 2 → ‖iteratedCovGrad (I := I) g₀ 0 2 j T‖ ≤ R) →
        (∀ j : ℕ, j ≤ a + 2 → ‖iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ≤ R) →
        ∀ (i : ℕ), ∀ (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 →
          ‖iteratedCovGrad (I := I) g₀ 2 2 i
              (linearizedRicciOrderZeroBaseCoeff (I := I) g₀ T T' hδ hδ' s)‖ ^ 2 ≤
            K i * (1 + ∑ j ∈ Finset.range (i + 3),
              (‖iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2 +
                ‖iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ^ 2)) := by
  obtain ⟨K, hK_nn, hK⟩ := ricciOrderZeroBaseCoeff_perOrder_l2_tameEnvelope
    (I := I) (M := M) g₀ a ha_super hR hδ₀
  refine ⟨K, hK_nn, ?_⟩
  intro T T' δ hδ_le hδ δ' hδ'_le hδ' hTball hT'ball i s hs
  obtain ⟨htie, hδP_le, hδP, hPball⟩ :=
    metricPerturbationPath_bounds hδ₀ hδ_le hδ'_le hδ hδ' hTball hT'ball hs
  have hwin := iteratedCovGrad_convexPerturbation_norm_sq_le g₀ T T' hs
  have hmain := hK (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
    (convexPerturbation (I := I) g₀ T T' s) hδP_le hδP htie hPball i
  calc ‖iteratedCovGrad (I := I) g₀ 2 2 i
          (linearizedRicciOrderZeroBaseCoeff (I := I) g₀ T T' hδ hδ' s)‖ ^ 2
      = ‖iteratedCovGrad (I := I) g₀ 2 2 i
          (ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀
              (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) -
            ricciOrderZeroCurvCoeff (I := I) (M := M) g₀
              (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s))‖ ^ 2 := rfl
    _ ≤ K i * (1 + ∑ j ∈ Finset.range (i + 3),
          ‖iteratedCovGrad (I := I) g₀ 0 2 j
            (convexPerturbation (I := I) g₀ T T' s)‖ ^ 2) := hmain
    _ ≤ K i * (1 + ∑ j ∈ Finset.range (i + 3),
          (‖iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2 +
            ‖iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ^ 2)) := by
        refine mul_le_mul_of_nonneg_left ?_ (hK_nn i)
        have hsum := Finset.sum_le_sum
          (fun j (_ : j ∈ Finset.range (i + 3)) => hwin j)
        linarith

open DifferentialGeometry.PDE.DeTurck.RicciLinearization
  (convexPerturbation convexPerturbation_gFibreOpBound metricPerturbationPath_inner_of_mem
    Icc_subset_metricPerturbationPathDomain) in
theorem linearizedRicciFirstOrderBaseCoeff_metricPerturbationPath_jetL2_perOrder_tameEnvelope
    (g₀ : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ K : ℕ → ℝ, (∀ i, 0 ≤ K i) ∧
      ∀ (T T' : SmoothCcTensor g₀ 0 2)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀)
        (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
        {δ' : ℝ} (_hδ'_le : δ' ≤ δ₀)
        (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ'),
        (∀ j : ℕ, j ≤ a + 2 → ‖iteratedCovGrad (I := I) g₀ 0 2 j T‖ ≤ R) →
        (∀ j : ℕ, j ≤ a + 2 → ‖iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ≤ R) →
        ∀ (i : ℕ), ∀ (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 →
          ‖iteratedCovGrad (I := I) g₀ 3 2 i
              (linearizedRicciFirstOrderBaseCoeff (I := I) g₀ T T' hδ hδ' s)‖ ^ 2 ≤
            K i * (1 + ∑ j ∈ Finset.range (i + 2),
              (‖iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2 +
                ‖iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ^ 2)) := by
  obtain ⟨K, hK_nn, hK⟩ := ricciFirstOrderKoszulCoeff_perOrder_l2_tameEnvelope
    (I := I) (M := M) g₀ a ha_super hR hδ₀
  refine ⟨K, hK_nn, ?_⟩
  intro T T' δ hδ_le hδ δ' hδ'_le hδ' hTball hT'ball i s hs
  obtain ⟨htie, hδP_le, hδP, hPball⟩ :=
    metricPerturbationPath_bounds hδ₀ hδ_le hδ'_le hδ hδ' hTball hT'ball hs
  have hwin := iteratedCovGrad_convexPerturbation_norm_sq_le g₀ T T' hs
  have hmain := hK (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
    (convexPerturbation (I := I) g₀ T T' s) hδP_le hδP htie hPball i
  calc ‖iteratedCovGrad (I := I) g₀ 3 2 i
          (linearizedRicciFirstOrderBaseCoeff (I := I) g₀ T T' hδ hδ' s)‖ ^ 2
      = ‖iteratedCovGrad (I := I) g₀ 3 2 i
          (ricciFirstOrderKoszulCoeff (I := I) (M := M) g₀
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s))‖ ^ 2 := rfl
    _ ≤ K i * (1 + ∑ j ∈ Finset.range (i + 2),
          ‖iteratedCovGrad (I := I) g₀ 0 2 j
            (convexPerturbation (I := I) g₀ T T' s)‖ ^ 2) := hmain
    _ ≤ K i * (1 + ∑ j ∈ Finset.range (i + 2),
          (‖iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2 +
            ‖iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ^ 2)) := by
        refine mul_le_mul_of_nonneg_left ?_ (hK_nn i)
        have hsum := Finset.sum_le_sum
          (fun j (_ : j ∈ Finset.range (i + 2)) => hwin j)
        linarith

section TopOrderSeparatedMetricPerturbationPath

open DifferentialGeometry.PDE.DeTurck.RicciLinearization
  (convexPerturbation convexPerturbation_gFibreOpBound metricPerturbationPath_inner_of_mem
    Icc_subset_metricPerturbationPathDomain)
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral (covGrad)

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
omit [CompactSpace M] [SigmaCompactSpace M] in
private lemma tsmRiemannianFiberNormSq_order_congr (g : SmoothRiemannianMetric I M)
    (r s : ℕ) {n n' : ℕ} (h : n = n') (S : SmoothCcTensor g r s) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g r (s + n) x
        ((iteratedCovGrad (I := I) g r s n S).toSection x) =
      riemannianFiberNormSq (I := I) (M := M) g r (s + n') x
        ((iteratedCovGrad (I := I) g r s n' S).toSection x) := by
  subst h; rfl

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma tsmOperatorFieldComposition_coeffCorner_split (g₀ : SmoothRiemannianMetric I M) (a b c : ℕ)
    (Φ : SmoothCcTensor g₀ b c) (W : SmoothCcTensor g₀ a b) (j : ℕ) :
    iteratedCovGrad (I := I) g₀ a c j (ccOperatorFieldComp (I := I) (M := M) g₀ a b c Φ W) =
      ccOperatorFieldComp (I := I) (M := M) g₀ a b (c + j)
          (iteratedCovGrad (I := I) g₀ b c j Φ) W +
        ∑ k ∈ Finset.range j,
          ccOperatorFieldComp (I := I) (M := M) g₀ a (b + (k + 1)) (c + j)
            (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g₀ b c Φ j (k + 1))
            (iteratedCovGrad (I := I) g₀ a b (k + 1) W) := by
  rw [iteratedCovGrad_operatorFieldComposition_eq (I := I) (M := M) g₀ a b c Φ W j]
  rw [Finset.sum_range_succ' (fun k =>
    ccOperatorFieldComp (I := I) (M := M) g₀ a (b + k) (c + j)
      (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g₀ b c Φ j k)
      (iteratedCovGrad (I := I) g₀ a b k W)) j]
  have hf0 : ccOperatorFieldComp (I := I) (M := M) g₀ a (b + 0) (c + j)
      (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g₀ b c Φ j 0)
      (iteratedCovGrad (I := I) g₀ a b 0 W) =
      ccOperatorFieldComp (I := I) (M := M) g₀ a b (c + j)
        (iteratedCovGrad (I := I) g₀ b c j Φ) W :=
    congrArg (fun Z : SmoothCcTensor g₀ b (c + j) =>
      ccOperatorFieldComp (I := I) (M := M) g₀ a b (c + j) Z W)
      (operatorFieldApplicationLeibnizPsi_zero_right (I := I) (M := M) g₀ b c Φ j)
  rw [hf0]
  exact add_comm _ _

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private theorem ricciFirstOrderKoszulCoeff_topTerm_pointwise_le
    (g₀ g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
    (htie : ∀ (y : M) (v w : TangentSpace I y),
      g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w)
    (i : ℕ) (ΛB : ℝ)
    (hBsup : ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g₀ 3 1 x
        ((pureTrace g₀ g₁ 1).toSection x) ≤ ΛB ^ 2)
    (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g₀ 3 (2 + i) x
        ((ccOperatorFieldComp (I := I) (M := M) g₀ 3 1 (2 + i)
          (iteratedCovGrad (I := I) g₀ 1 2 i (raisedKoszul (I := I) g₀ g₁))
          (pureTrace g₀ g₁ 1)).toSection x) ≤
      ΛB ^ 2 *
        riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (i + 1)) x
          ((iteratedCovGrad (I := I) g₀ 0 2 (i + 1) P).toSection x) := by
  rw [operatorFieldComposition_toSection (I := I) (M := M) g₀ 3 1 (2 + i)
    (iteratedCovGrad (I := I) g₀ 1 2 i (raisedKoszul (I := I) g₀ g₁))
    (pureTrace g₀ g₁ 1) x]
  refine le_trans (riemannianFiberNormSq_compRS_le_mul
    (I := I) (M := M) g₀ 3 1 (2 + i) x _ _) ?_
  have h1 :
      riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + i) x
          ((iteratedCovGrad (I := I) g₀ 1 2 i
            (raisedKoszul (I := I) g₀ g₁)).toSection x) ≤
        riemannianFiberNormSq (I := I) (M := M) g₀ 0
          (2 + (i + 1)) x
          ((iteratedCovGrad (I := I) g₀ 0 2 (i + 1) P).toSection x) :=
    DifferentialGeometry.Analysis.Parabolic.TensorSpectral.riemannianFiberNormSq_iteratedCovGrad_raisedKoszul_le
      (I := I) (M := M) g₀ g₁ P htie i x
  have h2 :
      riemannianFiberNormSq (I := I) (M := M) g₀ 3 1 x
          ((pureTrace g₀ g₁ 1).toSection x) ≤
        ΛB ^ 2 :=
    hBsup x
  calc
    riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + i) x
          ((iteratedCovGrad (I := I) g₀ 1 2 i
            (raisedKoszul (I := I) g₀ g₁)).toSection x) *
        riemannianFiberNormSq (I := I) (M := M) g₀ 3 1 x
          ((pureTrace g₀ g₁ 1).toSection x)
      ≤ (riemannianFiberNormSq (I := I) (M := M) g₀ 0
          (2 + (i + 1)) x
          ((iteratedCovGrad (I := I) g₀ 0 2 (i + 1) P).toSection x)) *
          ΛB ^ 2 := by
        refine mul_le_mul h1 h2
          (riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 3 1 x _) ?_
        have := riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0
          (2 + (i + 1)) x
          ((iteratedCovGrad (I := I) g₀ 0 2 (i + 1) P).toSection x)
        positivity
    _ = ΛB ^ 2 *
        riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (i + 1)) x
          ((iteratedCovGrad (I := I) g₀ 0 2 (i + 1) P).toSection x) := by
      ring

omit [NeZero (Module.finrank ℝ E)] in
private theorem ricciFirstOrderKoszulCoeff_topTerm_normSq_le
    (g₀ g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
    (htie : ∀ (y : M) (v w : TangentSpace I y),
      g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w)
    (i : ℕ) (ΛB : ℝ)
    (hBsup : ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g₀ 3 1 x
        ((pureTrace g₀ g₁ 1).toSection x) ≤ ΛB ^ 2) :
    ‖ccOperatorFieldComp (I := I) (M := M) g₀ 3 1 (2 + i)
        (iteratedCovGrad (I := I) g₀ 1 2 i (raisedKoszul (I := I) g₀ g₁))
        (pureTrace g₀ g₁ 1)‖ ^ 2 ≤
      ΛB ^ 2 * ‖iteratedCovGrad (I := I) g₀ 0 2 (i + 1) P‖ ^ 2 := by
  have hpt := ricciFirstOrderKoszulCoeff_topTerm_pointwise_le
    (I := I) (M := M) g₀ g₁ P htie i ΛB hBsup
  have hF_int : MeasureTheory.Integrable
      (fun x => ΛB ^ 2 *
        riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (i + 1)) x
          ((iteratedCovGrad (I := I) g₀ 0 2 (i + 1) P).toSection x))
      (riemannianVolumeMeasure (I := I) (M := M) g₀) :=
    (integrable_riemannianFiberNormSq_toSection
      (I := I) (M := M) g₀ 0 (2 + (i + 1))
      (iteratedCovGrad (I := I) g₀ 0 2 (i + 1) P)).const_mul _
  have key := normSq_le_integral_of_pointwise_fiberNormSq_le_rs
    (I := I) (M := M) g₀ 3 (2 + i)
    (ccOperatorFieldComp (I := I) (M := M) g₀ 3 1 (2 + i)
      (iteratedCovGrad (I := I) g₀ 1 2 i (raisedKoszul (I := I) g₀ g₁))
      (pureTrace g₀ g₁ 1))
    _ hF_int hpt
  refine le_trans key ?_
  rw [MeasureTheory.integral_const_mul]
  rw [← norm_sq_eq_integral_riemannianFiberNormSq
    (iteratedCovGrad (I := I) g₀ 0 2 (i + 1) P)]

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
private theorem ricciFirstOrderKoszulCoeff_lowerTerms_pointwise_le
    (g₀ g₁ : SmoothRiemannianMetric I M) (i : ℕ) (hipos : 1 ≤ i)
    (K1 : SmoothCcTensor g₀ 1 2) (W1 : SmoothCcTensor g₀ 3 1)
    (Hd : SmoothCcTensor g₀ 3 (2 + i))
    (hsplit : iteratedCovGrad (I := I) g₀ 3 2 i
        (ricciFirstOrderKoszulCoeff (I := I) (M := M) g₀ g₁) - Hd =
      ∑ k ∈ Finset.range i,
        ccOperatorFieldComp (I := I) (M := M) g₀ 3 (1 + (k + 1)) (2 + i)
          (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g₀ 1 2 K1 i (k + 1))
          (iteratedCovGrad (I := I) g₀ 3 1 (k + 1) W1))
    (ΛA : ℝ)
    (hKsup : ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g₀ 1 2 x (K1.toSection x) ≤ ΛA ^ 2)
    (grid : M → ℝ)
    (hgrid_def : grid = fun x =>
      ∑ n ∈ Finset.range ((i - 1) + 1),
        riemannianFiberNormSq (I := I) (M := M) g₀ 1 (3 + n) x
            ((iteratedCovGrad (I := I) g₀ 1 3 n
              (covGrad (I := I) (M := M) g₀ 1 2 K1)).toSection x)
          * ∑ l ∈ Finset.range ((i - 1) + 1 - n),
              riemannianFiberNormSq (I := I) (M := M) g₀ 3 (1 + l) x
                ((iteratedCovGrad (I := I) g₀ 3 1 l W1).toSection x))
    (hgrid_nn : ∀ x : M, 0 ≤ grid x) :
    ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g₀ 3 (2 + i) x
          ((iteratedCovGrad (I := I) g₀ 3 2 i
            (ricciFirstOrderKoszulCoeff (I := I) (M := M) g₀ g₁) - Hd).toSection x) ≤
        (i : ℝ) ^ 2 * diagonalGridGrowthFactor (E := E) i *
          (ΛA ^ 2 * riemannianFiberNormSq (I := I) (M := M) g₀ 3 (1 + i) x
              ((iteratedCovGrad (I := I) g₀ 3 1 i W1).toSection x) +
            grid x) := by
  intro x
  rw [hsplit]
  rw [SmoothCcTensor.toSection_sum_apply]
  refine le_trans (riemannianFiberNormSq_sum_le_card_mul
    (I := I) (M := M) g₀ 3 (2 + i) x (Finset.range i) _) ?_
  rw [Finset.card_range]
  have hterm : ∀ k ∈ Finset.range i,
      riemannianFiberNormSq (I := I) (M := M) g₀ 3 (2 + i) x
        ((ccOperatorFieldComp (I := I) (M := M) g₀ 3 (1 + (k + 1)) (2 + i)
          (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g₀ 1 2 K1 i (k + 1))
          (iteratedCovGrad (I := I) g₀ 3 1 (k + 1) W1)).toSection x) ≤
      diagonalGridGrowthFactor (E := E) i *
        (ΛA ^ 2 * riemannianFiberNormSq (I := I) (M := M) g₀ 3 (1 + i) x
            ((iteratedCovGrad (I := I) g₀ 3 1 i W1).toSection x) +
          grid x) := by
    intro k hk
    rw [Finset.mem_range] at hk
    rw [operatorFieldComposition_toSection (I := I) (M := M) g₀ 3 (1 + (k + 1)) (2 + i)
      (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g₀ 1 2 K1 i (k + 1))
      (iteratedCovGrad (I := I) g₀ 3 1 (k + 1) W1) x]
    refine le_trans (riemannianFiberNormSq_compRS_le_mul
      (I := I) (M := M) g₀ 3 (1 + (k + 1)) (2 + i) x _ _) ?_
    have hPsi :
        riemannianFiberNormSq (I := I) (M := M) g₀
            (1 + (k + 1)) (2 + i) x
            ((operatorFieldApplicationLeibnizPsi (I := I) (M := M) g₀ 1 2 K1 i
              (k + 1)).toSection x) ≤
          diagonalGridGrowthFactor (E := E) i *
            riemannianFiberNormSq (I := I) (M := M) g₀ 1
              (2 + (i - (k + 1))) x
              ((iteratedCovGrad (I := I) g₀ 1 2
                (i - (k + 1)) K1).toSection x) := by
      have hw := riemannianFiberNormSq_iteratedCovGrad_operatorFieldApplicationLeibnizPsi_window_le
        (I := I) (M := M) g₀ 1 2 K1 i (k + 1) 0 (by omega) x
      rw [iteratedCovGrad_zero] at hw
      rw [tsmRiemannianFiberNormSq_order_congr (I := I) (M := M) g₀ 1 2
        (show (i - (k + 1)) + 0 = i - (k + 1) from by omega) K1 x] at hw
      exact hw
    have hprod :
        riemannianFiberNormSq (I := I) (M := M) g₀ 1
            (2 + (i - (k + 1))) x
            ((iteratedCovGrad (I := I) g₀ 1 2
              (i - (k + 1)) K1).toSection x) *
          riemannianFiberNormSq (I := I) (M := M) g₀ 3
            (1 + (k + 1)) x
            ((iteratedCovGrad (I := I) g₀ 3 1
              (k + 1) W1).toSection x) ≤
        ΛA ^ 2 * riemannianFiberNormSq (I := I) (M := M) g₀ 3 (1 + i) x
            ((iteratedCovGrad (I := I) g₀ 3 1 i W1).toSection x) +
          grid x := by
      by_cases hki : k + 1 = i
      · have hzero : i - (k + 1) = 0 := by omega
        rw [hzero, iteratedCovGrad_zero]
        have hle1 :
            riemannianFiberNormSq (I := I) (M := M) g₀ 1 2 x
                (K1.toSection x) *
              riemannianFiberNormSq (I := I) (M := M) g₀ 3
                (1 + (k + 1)) x
                ((iteratedCovGrad (I := I) g₀ 3 1
                  (k + 1) W1).toSection x) ≤
            ΛA ^ 2 * riemannianFiberNormSq (I := I) (M := M) g₀ 3
              (1 + i) x
              ((iteratedCovGrad (I := I) g₀ 3 1 i W1).toSection x) := by
          rw [hki]
          refine mul_le_mul_of_nonneg_right (hKsup x) ?_
          exact riemannianFiberNormSq_nonneg
            (I := I) (M := M) g₀ 3 (1 + i) x _
        linarith [hgrid_nn x]
      · have hk2 : k + 2 ≤ i := by omega
        have hcomm :
            riemannianFiberNormSq (I := I) (M := M) g₀ 1
                (2 + (i - (k + 1))) x
                ((iteratedCovGrad (I := I) g₀ 1 2
                  (i - (k + 1)) K1).toSection x) =
              riemannianFiberNormSq (I := I) (M := M) g₀ 1
                (3 + (i - (k + 2))) x
                ((iteratedCovGrad (I := I) g₀ 1 3 (i - (k + 2))
                  (covGrad (I := I) (M := M) g₀ 1 2 K1)).toSection x) := by
          have h := riemannianFiberNormSq_iteratedCovGrad_covGrad_comm_rs
            (I := I) (M := M) g₀ 1 2 (i - (k + 2)) K1 x
          rw [tsmRiemannianFiberNormSq_order_congr (I := I) (M := M) g₀ 1 2
            (show (i - (k + 2)) + 1 = i - (k + 1) from by omega) K1 x] at h
          exact h.symm
        rw [hcomm]
        have hsingle :
            riemannianFiberNormSq (I := I) (M := M) g₀ 1
                (3 + (i - (k + 2))) x
                ((iteratedCovGrad (I := I) g₀ 1 3 (i - (k + 2))
                  (covGrad (I := I) (M := M) g₀ 1 2 K1)).toSection x) *
              riemannianFiberNormSq (I := I) (M := M) g₀ 3
                (1 + (k + 1)) x
                ((iteratedCovGrad (I := I) g₀ 3 1
                  (k + 1) W1).toSection x) ≤
            grid x := by
          rw [hgrid_def]
          have hmem : i - (k + 2) ∈ Finset.range ((i - 1) + 1) :=
            Finset.mem_range.mpr (by omega)
          have hinner :
              riemannianFiberNormSq (I := I) (M := M) g₀ 3
                  (1 + (k + 1)) x
                  ((iteratedCovGrad (I := I) g₀ 3 1
                    (k + 1) W1).toSection x) ≤
                ∑ l ∈ Finset.range ((i - 1) + 1 - (i - (k + 2))),
                  riemannianFiberNormSq (I := I) (M := M) g₀ 3
                    (1 + l) x
                    ((iteratedCovGrad (I := I) g₀ 3 1 l W1).toSection x) :=
            Finset.single_le_sum
              (f := fun l => riemannianFiberNormSq
                (I := I) (M := M) g₀ 3 (1 + l) x
                ((iteratedCovGrad (I := I) g₀ 3 1 l W1).toSection x))
              (fun l _ => riemannianFiberNormSq_nonneg
                (I := I) (M := M) g₀ 3 (1 + l) x _)
              (Finset.mem_range.mpr (by omega))
          refine le_trans (mul_le_mul_of_nonneg_left hinner
            (riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 1
              (3 + (i - (k + 2))) x _)) ?_
          exact Finset.single_le_sum
            (f := fun n =>
              riemannianFiberNormSq (I := I) (M := M) g₀ 1 (3 + n) x
                  ((iteratedCovGrad (I := I) g₀ 1 3 n
                    (covGrad (I := I) (M := M) g₀ 1 2 K1)).toSection x)
                * ∑ l ∈ Finset.range ((i - 1) + 1 - n),
                    riemannianFiberNormSq (I := I) (M := M) g₀ 3
                      (1 + l) x
                      ((iteratedCovGrad (I := I) g₀ 3 1 l W1).toSection x))
            (fun n _ => mul_nonneg
              (riemannianFiberNormSq_nonneg
                (I := I) (M := M) g₀ 1 (3 + n) x _)
              (Finset.sum_nonneg (fun l _ =>
                riemannianFiberNormSq_nonneg
                  (I := I) (M := M) g₀ 3 (1 + l) x _)))
            hmem
        have hA_nn :
            0 ≤ ΛA ^ 2 * riemannianFiberNormSq
              (I := I) (M := M) g₀ 3 (1 + i) x
              ((iteratedCovGrad (I := I) g₀ 3 1 i W1).toSection x) :=
          mul_nonneg (sq_nonneg ΛA)
            (riemannianFiberNormSq_nonneg
              (I := I) (M := M) g₀ 3 (1 + i) x _)
        linarith
    calc
      riemannianFiberNormSq (I := I) (M := M) g₀
            (1 + (k + 1)) (2 + i) x
            ((operatorFieldApplicationLeibnizPsi (I := I) (M := M) g₀ 1 2 K1 i
              (k + 1)).toSection x) *
          riemannianFiberNormSq (I := I) (M := M) g₀ 3
            (1 + (k + 1)) x
            ((iteratedCovGrad (I := I) g₀ 3 1 (k + 1) W1).toSection x)
        ≤ (diagonalGridGrowthFactor (E := E) i *
            riemannianFiberNormSq (I := I) (M := M) g₀ 1
              (2 + (i - (k + 1))) x
              ((iteratedCovGrad (I := I) g₀ 1 2
                (i - (k + 1)) K1).toSection x)) *
            riemannianFiberNormSq (I := I) (M := M) g₀ 3
              (1 + (k + 1)) x
              ((iteratedCovGrad (I := I) g₀ 3 1
                (k + 1) W1).toSection x) := by
          refine mul_le_mul_of_nonneg_right hPsi ?_
          exact riemannianFiberNormSq_nonneg
            (I := I) (M := M) g₀ 3 (1 + (k + 1)) x _
    _ = diagonalGridGrowthFactor (E := E) i *
          (riemannianFiberNormSq (I := I) (M := M) g₀ 1
              (2 + (i - (k + 1))) x
              ((iteratedCovGrad (I := I) g₀ 1 2
                (i - (k + 1)) K1).toSection x) *
            riemannianFiberNormSq (I := I) (M := M) g₀ 3
              (1 + (k + 1)) x
              ((iteratedCovGrad (I := I) g₀ 3 1
                (k + 1) W1).toSection x)) := by
        ring
    _ ≤ diagonalGridGrowthFactor (E := E) i *
          (ΛA ^ 2 * riemannianFiberNormSq
              (I := I) (M := M) g₀ 3 (1 + i) x
              ((iteratedCovGrad (I := I) g₀ 3 1 i W1).toSection x) +
            grid x) :=
      mul_le_mul_of_nonneg_left hprod (diagonalGridGrowthFactor_nonneg (E := E) i)
  calc
    ((i : ℕ) : ℝ) * ∑ k ∈ Finset.range i,
        riemannianFiberNormSq (I := I) (M := M) g₀ 3 (2 + i) x
          ((ccOperatorFieldComp (I := I) (M := M) g₀ 3
            (1 + (k + 1)) (2 + i)
            (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g₀ 1 2 K1 i (k + 1))
            (iteratedCovGrad (I := I) g₀ 3 1 (k + 1) W1)).toSection x)
      ≤ ((i : ℕ) : ℝ) * ∑ k ∈ Finset.range i,
          diagonalGridGrowthFactor (E := E) i *
            (ΛA ^ 2 * riemannianFiberNormSq
                (I := I) (M := M) g₀ 3 (1 + i) x
                ((iteratedCovGrad (I := I) g₀ 3 1 i W1).toSection x) +
              grid x) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum hterm) (Nat.cast_nonneg i)
    _ = (i : ℝ) ^ 2 * diagonalGridGrowthFactor (E := E) i *
        (ΛA ^ 2 * riemannianFiberNormSq
            (I := I) (M := M) g₀ 3 (1 + i) x
            ((iteratedCovGrad (I := I) g₀ 3 1 i W1).toSection x) +
          grid x) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring

theorem ricciFirstOrderKoszulCoeff_perOrder_l2_topOrderSeparated_up_to_order
    (g₀ : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ Ktop : ℝ, 0 ≤ Ktop ∧ ∃ Kc : ℕ → ℝ, (∀ i, 0 ≤ Kc i) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀)
        (_hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P) δ)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w),
        (∀ j : ℕ, j ≤ a + 2 → ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ≤ R) →
        ∀ (i : ℕ), i ≤ a →
          ∃ Hd : SmoothCcTensor g₀ 3 (2 + i),
            (∀ x : M,
              riemannianFiberNormSq (I := I) (M := M) g₀ 3 (2 + i) x (Hd.toSection x) ≤
                Ktop * riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (i + 1)) x
                  ((iteratedCovGrad (I := I) g₀ 0 2 (i + 1) P).toSection x)) ∧
            ‖Hd‖ ^ 2 ≤ Ktop * ‖iteratedCovGrad (I := I) g₀ 0 2 (i + 1) P‖ ^ 2 ∧
            ‖iteratedCovGrad (I := I) g₀ 3 2 i
                (ricciFirstOrderKoszulCoeff (I := I) (M := M) g₀ g₁) - Hd‖ ^ 2 ≤
              Kc i * (1 + ∑ j ∈ Finset.range (i + 1),
                ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) := by
  classical
  have : IsFiniteMeasure (riemannianVolumeMeasure (I := I) (M := M) g₀) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g₀
  obtain ⟨ΛA, FA, hΛA_nn, hFA_nn, hAfeed⟩ :=
    raisedKoszul_jet_bounds g₀ a ha_super hR
  obtain ⟨ΛB, FB, hΛB_nn, hFB_nn, hBfeed⟩ :=
    pureTrace_order0sup_jetL2_ballUniform 1
      (I := I) (M := M) g₀ a ha_super hR hδ₀
  set Cta : ℕ → ℝ := fun i =>
    (exists_integrated_iteratedCovGrad_diagonalProductGrid_twoTerm_rs_le
      (I := I) (M := M) g₀ 1 3 3 1 (i - 1)).choose with hCta_def
  have hCta_nn : ∀ i, 0 ≤ Cta i := fun i =>
    (exists_integrated_iteratedCovGrad_diagonalProductGrid_twoTerm_rs_le
      (I := I) (M := M) g₀ 1 3 3 1 (i - 1)).choose_spec.1
  refine ⟨ΛB ^ 2, by positivity, ?_⟩
  refine ⟨fun i => (i : ℝ) ^ 2 * diagonalGridGrowthFactor (E := E) i *
      (ΛA ^ 2 * FB i + Cta i * (ΛB ^ 2 * FA i + ΛA ^ 2 * FB i)),
    fun i => mul_nonneg (mul_nonneg (sq_nonneg _) (diagonalGridGrowthFactor_nonneg (E := E) i))
      (add_nonneg (mul_nonneg (sq_nonneg ΛA) (hFB_nn i))
        (mul_nonneg (hCta_nn i)
          (add_nonneg (mul_nonneg (sq_nonneg ΛB) (hFA_nn i))
            (mul_nonneg (sq_nonneg ΛA) (hFB_nn i))))), ?_⟩
  intro g₁ P δ hδ_le hδ htie hPball i hia
  obtain ⟨hAlow, hAsum⟩ := hAfeed g₁ P htie hPball
  have hAsup := hAlow 0 (Nat.zero_le _)
  simp only [iteratedCovGrad_zero, Nat.add_zero] at hAsup
  obtain ⟨hBsup, hBsum⟩ := hBfeed g₁ P hδ_le hδ htie hPball
  set K1 : SmoothCcTensor g₀ 1 2 := raisedKoszul (I := I) g₀ g₁ with hK1_def
  set W1 : SmoothCcTensor g₀ 3 1 := pureTrace g₀ g₁ 1 with hW1_def
  have hSsup : ∀ x : M,
      riemannianFiberNormSq g₀ 1 3 x ((covGrad g₀ 1 2 K1).toSection x) ≤ ΛA ^ 2 := by
    intro x
    have hcomm := riemannianFiberNormSq_iteratedCovGrad_covGrad_comm_rs g₀ 1 2 0 K1 x
    rw [iteratedCovGrad_zero] at hcomm
    exact hcomm.trans_le (hAlow 1 le_rfl x)
  set Hd : SmoothCcTensor g₀ 3 (2 + i) :=
    ccOperatorFieldComp (I := I) (M := M) g₀ 3 1 (2 + i)
      (iteratedCovGrad (I := I) g₀ 1 2 i K1) W1 with hHd_def
  have hsplit : iteratedCovGrad (I := I) g₀ 3 2 i
        (ricciFirstOrderKoszulCoeff (I := I) (M := M) g₀ g₁) - Hd =
      ∑ k ∈ Finset.range i,
        ccOperatorFieldComp (I := I) (M := M) g₀ 3 (1 + (k + 1)) (2 + i)
          (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g₀ 1 2 K1 i (k + 1))
          (iteratedCovGrad (I := I) g₀ 3 1 (k + 1) W1) := by
    rw [show (ricciFirstOrderKoszulCoeff (I := I) (M := M) g₀ g₁) =
        ccOperatorFieldComp (I := I) (M := M) g₀ 3 1 2 K1 W1 from by
      rw [hK1_def, hW1_def]
      exact ricciFirstOrderKoszulCoeff_eq_raisedKoszul_contract_cometricDoubleTraceCastG0 (I := I)
        (M := M) g₀ g₁]
    rw [tsmOperatorFieldComposition_coeffCorner_split (I := I) (M := M) g₀ 3 1 2 K1 W1 i]
    rw [hHd_def]
    exact add_sub_cancel_left _ _
  refine ⟨Hd, ?_, ?_, ?_⟩
  · intro x
    rw [hHd_def, hK1_def, hW1_def]
    exact ricciFirstOrderKoszulCoeff_topTerm_pointwise_le
      (I := I) (M := M) g₀ g₁ P htie i ΛB hBsup x
  · rw [hHd_def, hK1_def, hW1_def]
    exact ricciFirstOrderKoszulCoeff_topTerm_normSq_le
      (I := I) (M := M) g₀ g₁ P htie i ΛB hBsup
  · by_cases hi0 : i = 0
    · subst hi0
      rw [hsplit, Finset.sum_range_zero]
      have hz0 : ‖(0 : SmoothCcTensor g₀ 3 (2 + 0))‖ ^ 2 = 0 := by
        rw [norm_sq_eq_integral_riemannianFiberNormSq
          (0 : SmoothCcTensor g₀ 3 (2 + 0))]
        rw [show (fun x : M => riemannianFiberNormSq (I := I) (M := M) g₀ 3 (2 + 0) x
            ((0 : SmoothCcTensor g₀ 3 (2 + 0)).toSection x)) = (fun _ : M => (0 : ℝ))
            from funext (fun x => by
          rw [SmoothCcTensor.toSection_zero]
          simp only [ContMDiffSection.coe_zero, Pi.zero_apply]
          exact riemannianFiberNormSq_zero (I := I) (M := M) g₀ 3 (2 + 0) x)]
        simp
      rw [hz0]
      have hsum_nn : (0 : ℝ) ≤ ∑ j ∈ Finset.range (0 + 1),
          ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2 :=
        Finset.sum_nonneg fun j _ => sq_nonneg _
      have hKcC_nn : (0 : ℝ) ≤ ((0 : ℕ) : ℝ) ^ 2 * diagonalGridGrowthFactor (E := E) 0 *
          (ΛA ^ 2 * FB 0 + Cta 0 * (ΛB ^ 2 * FA 0 + ΛA ^ 2 * FB 0)) :=
        mul_nonneg (mul_nonneg (sq_nonneg _) (diagonalGridGrowthFactor_nonneg (E := E) 0))
          (add_nonneg (mul_nonneg (sq_nonneg ΛA) (hFB_nn 0))
            (mul_nonneg (hCta_nn 0) (add_nonneg (mul_nonneg (sq_nonneg ΛB) (hFA_nn 0))
              (mul_nonneg (sq_nonneg ΛA) (hFB_nn 0)))))
      exact mul_nonneg hKcC_nn (add_nonneg zero_le_one hsum_nn)
    · have hipos : 1 ≤ i := Nat.pos_of_ne_zero hi0
      set grid : M → ℝ := fun x =>
        ∑ n ∈ Finset.range ((i - 1) + 1),
          riemannianFiberNormSq (I := I) (M := M) g₀ 1 (3 + n) x
              ((iteratedCovGrad (I := I) g₀ 1 3 n
                (covGrad (I := I) (M := M) g₀ 1 2 K1)).toSection x)
            * ∑ l ∈ Finset.range ((i - 1) + 1 - n),
                riemannianFiberNormSq (I := I) (M := M) g₀ 3 (1 + l) x
                  ((iteratedCovGrad (I := I) g₀ 3 1 l W1).toSection x) with hgrid_def
      obtain ⟨hgrid_int, hgrid_bound⟩ :=
        (exists_integrated_iteratedCovGrad_diagonalProductGrid_twoTerm_rs_le
          (I := I) (M := M) g₀ 1 3 3 1 (i - 1)).choose_spec.2
          (covGrad (I := I) (M := M) g₀ 1 2 K1) W1 ΛA ΛB hΛA_nn hΛB_nn hSsup
          (fun x => by
            have h := hBsup x
            rw [hW1_def]
            exact h)
      have hgrid_nn : ∀ x : M, 0 ≤ grid x := by
        intro x
        refine Finset.sum_nonneg (fun n _ => ?_)
        refine mul_nonneg (riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 1 (3 + n) x _)
          (Finset.sum_nonneg (fun l _ =>
            riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 3 (1 + l) x _))
      have hKsup : ∀ x : M,
          riemannianFiberNormSq (I := I) (M := M) g₀ 1 2 x
            (K1.toSection x) ≤ ΛA ^ 2 := by
        intro x
        rw [hK1_def]
        exact hAsup x
      have hpt := ricciFirstOrderKoszulCoeff_lowerTerms_pointwise_le
        (I := I) (M := M) g₀ g₁ i hipos K1 W1 Hd hsplit ΛA hKsup
        grid hgrid_def hgrid_nn
      have hF_int : MeasureTheory.Integrable
          (fun x => (i : ℝ) ^ 2 * diagonalGridGrowthFactor (E := E) i *
            (ΛA ^ 2 * riemannianFiberNormSq (I := I) (M := M) g₀ 3 (1 + i) x
                ((iteratedCovGrad (I := I) g₀ 3 1 i W1).toSection x) +
              grid x))
          (riemannianVolumeMeasure (I := I) (M := M) g₀) := by
        refine MeasureTheory.Integrable.const_mul ?_ _
        refine MeasureTheory.Integrable.add ?_ hgrid_int
        exact (integrable_riemannianFiberNormSq_toSection (I := I) (M := M) g₀ 3 (1 + i)
          (iteratedCovGrad (I := I) g₀ 3 1 i W1)).const_mul _
      have key := normSq_le_integral_of_pointwise_fiberNormSq_le_rs (I := I) (M := M)
        g₀ 3 (2 + i)
        (iteratedCovGrad (I := I) g₀ 3 2 i
          (ricciFirstOrderKoszulCoeff (I := I) (M := M) g₀ g₁) - Hd)
        _ hF_int hpt
      refine le_trans key ?_
      rw [MeasureTheory.integral_const_mul]
      rw [MeasureTheory.integral_add ((integrable_riemannianFiberNormSq_toSection
        (I := I) (M := M) g₀ 3 (1 + i)
        (iteratedCovGrad (I := I) g₀ 3 1 i W1)).const_mul _) hgrid_int]
      rw [MeasureTheory.integral_const_mul]
      have hW1i : (∫ x, riemannianFiberNormSq (I := I) (M := M) g₀ 3 (1 + i) x
            ((iteratedCovGrad (I := I) g₀ 3 1 i W1).toSection x)
            ∂(riemannianVolumeMeasure (I := I) (M := M) g₀)) ≤ FB i := by
        rw [← norm_sq_eq_integral_riemannianFiberNormSq
          (iteratedCovGrad (I := I) g₀ 3 1 i W1)]
        have h1 : ‖iteratedCovGrad (I := I) g₀ 3 1 i W1‖ ^ 2 ≤
            ∑ l ∈ Finset.range (i + 1), ‖iteratedCovGrad (I := I) g₀ 3 1 l W1‖ ^ 2 :=
          Finset.single_le_sum
            (f := fun l => ‖iteratedCovGrad (I := I) g₀ 3 1 l W1‖ ^ 2)
            (fun l _ => sq_nonneg _) (Finset.mem_range.mpr (by omega))
        refine le_trans h1 ?_
        have h := hBsum i hia
        rw [hW1_def]
        exact h
      have hgridI : (∫ x, grid x
            ∂(riemannianVolumeMeasure (I := I) (M := M) g₀)) ≤
          Cta i * (ΛB ^ 2 * FA i + ΛA ^ 2 * FB i) := by
        refine le_trans hgrid_bound ?_
        rw [hCta_def]
        refine mul_le_mul_of_nonneg_left ?_ (hCta_nn i)
        have hKsum : (∑ n ∈ Finset.range ((i - 1) + 1),
            ‖iteratedCovGrad (I := I) g₀ 1 3 n
              (covGrad (I := I) (M := M) g₀ 1 2 K1)‖ ^ 2) ≤ FA i := by
          have hshift : (∑ n ∈ Finset.range ((i - 1) + 1),
              ‖iteratedCovGrad (I := I) g₀ 1 3 n
                (covGrad (I := I) (M := M) g₀ 1 2 K1)‖ ^ 2) =
              ∑ n ∈ Finset.range ((i - 1) + 1),
                ‖iteratedCovGrad (I := I) g₀ 1 2 (n + 1) K1‖ ^ 2 :=
            Finset.sum_congr rfl (fun n _ =>
              congrArg (fun t : ℝ => t ^ 2) (by
                have hh := norm_iteratedCovGrad_comp g₀ 1 2 1 n K1
                rw [Nat.add_comm 1 n] at hh
                exact hh))
          rw [hshift]
          have hsub : (∑ n ∈ Finset.range ((i - 1) + 1),
              ‖iteratedCovGrad (I := I) g₀ 1 2 (n + 1) K1‖ ^ 2) ≤
              ∑ m ∈ Finset.range (i + 1), ‖iteratedCovGrad (I := I) g₀ 1 2 m K1‖ ^ 2 := by
            have himg : (∑ n ∈ Finset.range ((i - 1) + 1),
                ‖iteratedCovGrad (I := I) g₀ 1 2 (n + 1) K1‖ ^ 2) =
                ∑ m ∈ (Finset.range ((i - 1) + 1)).image (fun n => n + 1),
                  ‖iteratedCovGrad (I := I) g₀ 1 2 m K1‖ ^ 2 := by
              rw [Finset.sum_image (fun n₁ _ n₂ _ h => by omega)]
            rw [himg]
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun m _ _ => sq_nonneg _)
            intro m hm
            rw [Finset.mem_image] at hm
            obtain ⟨n, hn, rfl⟩ := hm
            rw [Finset.mem_range] at hn ⊢
            omega
          refine le_trans hsub ?_
          have h := hAsum i (by omega)
          rw [hK1_def]
          exact h
        have hWsum : (∑ l ∈ Finset.range ((i - 1) + 1),
            ‖iteratedCovGrad (I := I) g₀ 3 1 l W1‖ ^ 2) ≤ FB i := by
          have hsub : (∑ l ∈ Finset.range ((i - 1) + 1),
              ‖iteratedCovGrad (I := I) g₀ 3 1 l W1‖ ^ 2) ≤
              ∑ l ∈ Finset.range (i + 1), ‖iteratedCovGrad (I := I) g₀ 3 1 l W1‖ ^ 2 := by
            refine Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.range_subset_range.mpr (by omega)) (fun l _ _ => sq_nonneg _)
          refine le_trans hsub ?_
          have h := hBsum i hia
          rw [hW1_def]
          exact h
        exact add_le_add (mul_le_mul_of_nonneg_left hKsum (sq_nonneg ΛB))
          (mul_le_mul_of_nonneg_left hWsum (sq_nonneg ΛA))
      have hsum_nn : (0 : ℝ) ≤ ∑ j ∈ Finset.range (i + 1),
          ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2 :=
        Finset.sum_nonneg fun j _ => sq_nonneg _
      have hfin : (i : ℝ) ^ 2 * diagonalGridGrowthFactor (E := E) i *
          (ΛA ^ 2 * (∫ x, riemannianFiberNormSq (I := I) (M := M) g₀ 3 (1 + i) x
              ((iteratedCovGrad (I := I) g₀ 3 1 i W1).toSection x)
              ∂(riemannianVolumeMeasure (I := I) (M := M) g₀)) +
            ∫ x, grid x ∂(riemannianVolumeMeasure (I := I) (M := M) g₀)) ≤
          (i : ℝ) ^ 2 * diagonalGridGrowthFactor (E := E) i *
            (ΛA ^ 2 * FB i + Cta i * (ΛB ^ 2 * FA i + ΛA ^ 2 * FB i)) := by
        refine mul_le_mul_of_nonneg_left ?_
          (mul_nonneg (sq_nonneg _) (diagonalGridGrowthFactor_nonneg (E := E) i))
        exact add_le_add (mul_le_mul_of_nonneg_left hW1i (sq_nonneg ΛA)) hgridI
      refine le_trans hfin ?_
      have hKcC_nn : (0 : ℝ) ≤ (i : ℝ) ^ 2 * diagonalGridGrowthFactor (E := E) i *
          (ΛA ^ 2 * FB i + Cta i * (ΛB ^ 2 * FA i + ΛA ^ 2 * FB i)) :=
        mul_nonneg (mul_nonneg (sq_nonneg _) (diagonalGridGrowthFactor_nonneg (E := E) i))
          (add_nonneg (mul_nonneg (sq_nonneg ΛA) (hFB_nn i))
            (mul_nonneg (hCta_nn i) (add_nonneg (mul_nonneg (sq_nonneg ΛB) (hFA_nn i))
              (mul_nonneg (sq_nonneg ΛA) (hFB_nn i)))))
      rw [← mul_one ((i : ℝ) ^ 2 * diagonalGridGrowthFactor (E := E) i *
        (ΛA ^ 2 * FB i + Cta i * (ΛB ^ 2 * FA i + ΛA ^ 2 * FB i)))]
      exact mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right hsum_nn) hKcC_nn

omit [CompactSpace M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
lemma tsmConvex_jet_eq (g₀ : SmoothRiemannianMetric I M)
    (T T' : SmoothCcTensor g₀ 0 2) (s : ℝ) (j : ℕ) :
    iteratedCovGrad (I := I) g₀ 0 2 j (convexPerturbation (I := I) g₀ T T' s) =
      (1 - s) • iteratedCovGrad (I := I) g₀ 0 2 j T' +
        s • iteratedCovGrad (I := I) g₀ 0 2 j T := by
  rw [show convexPerturbation (I := I) g₀ T T' s = (1 - s) • T' + s • T from rfl,
    iteratedCovGrad_add, DifferentialGeometry.Analysis.Spectral.iteratedCovGrad_smul, DifferentialGeometry.Analysis.Spectral.iteratedCovGrad_smul]

omit [CompactSpace M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
private lemma tsmConvex_riemannianFiberNormSq_le (g₀ : SmoothRiemannianMetric I M)
    (T T' : SmoothCcTensor g₀ 0 2) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (j : ℕ) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + j) x
        ((iteratedCovGrad (I := I) g₀ 0 2 j
          (convexPerturbation (I := I) g₀ T T' s)).toSection x) ≤
      2 * riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + j) x
          ((iteratedCovGrad (I := I) g₀ 0 2 j T).toSection x) +
        2 * riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + j) x
          ((iteratedCovGrad (I := I) g₀ 0 2 j T').toSection x) := by
  have hs0 : (0 : ℝ) ≤ s := hs.1
  have hs1 : s ≤ 1 := hs.2
  rw [tsmConvex_jet_eq (I := I) (M := M) g₀ T T' s j]
  rw [show (((1 - s) • iteratedCovGrad (I := I) g₀ 0 2 j T' +
        s • iteratedCovGrad (I := I) g₀ 0 2 j T).toSection x) =
      ((1 - s) • iteratedCovGrad (I := I) g₀ 0 2 j T').toSection x +
        (s • iteratedCovGrad (I := I) g₀ 0 2 j T).toSection x from by
    rw [SmoothCcTensor.toSection_add]; rfl]
  refine le_trans (riemannianFiberNormSq_add_le (I := I) (M := M) g₀ 0 (2 + j) x _ _) ?_
  rw [show (((1 - s) • iteratedCovGrad (I := I) g₀ 0 2 j T').toSection x) =
      (1 - s) • ((iteratedCovGrad (I := I) g₀ 0 2 j T').toSection x) from by
    rw [SmoothCcTensor.toSection_smul]; rfl]
  rw [show ((s • iteratedCovGrad (I := I) g₀ 0 2 j T).toSection x) =
      s • ((iteratedCovGrad (I := I) g₀ 0 2 j T).toSection x) from by
    rw [SmoothCcTensor.toSection_smul]; rfl]
  rw [DifferentialGeometry.TensorMetric.riemannianFiberNormSq_smul (I := I) (M := M) g₀ 0 (2 + j) x (1 - s) _]
  rw [DifferentialGeometry.TensorMetric.riemannianFiberNormSq_smul (I := I) (M := M) g₀ 0 (2 + j) x s _]
  have h1 : (1 - s) ^ 2 ≤ 1 := by nlinarith
  have h2 : s ^ 2 ≤ 1 := by nlinarith
  have hT_nn := riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + j) x
    ((iteratedCovGrad (I := I) g₀ 0 2 j T).toSection x)
  have hT'_nn := riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + j) x
    ((iteratedCovGrad (I := I) g₀ 0 2 j T').toSection x)
  nlinarith

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
private lemma tsmConvex_normSq_le (g₀ : SmoothRiemannianMetric I M)
    (T T' : SmoothCcTensor g₀ 0 2) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (j : ℕ) :
    ‖iteratedCovGrad (I := I) g₀ 0 2 j (convexPerturbation (I := I) g₀ T T' s)‖ ^ 2 ≤
      2 * ‖iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2 +
        2 * ‖iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ^ 2 := by
  have hs0 : (0 : ℝ) ≤ s := hs.1
  have hs1 : s ≤ 1 := hs.2
  have h1ms : (0 : ℝ) ≤ 1 - s := by linarith
  have hnorm : ‖iteratedCovGrad (I := I) g₀ 0 2 j
      (convexPerturbation (I := I) g₀ T T' s)‖ ≤
      (1 - s) * ‖iteratedCovGrad (I := I) g₀ 0 2 j T'‖ +
        s * ‖iteratedCovGrad (I := I) g₀ 0 2 j T‖ := by
    rw [tsmConvex_jet_eq (I := I) (M := M) g₀ T T' s j]
    refine le_trans (norm_add_le _ _) ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg h1ms, abs_of_nonneg hs0]
  have hnn := norm_nonneg (iteratedCovGrad (I := I) g₀ 0 2 j
    (convexPerturbation (I := I) g₀ T T' s))
  have hT_nn := norm_nonneg (iteratedCovGrad (I := I) g₀ 0 2 j T)
  have hT'_nn := norm_nonneg (iteratedCovGrad (I := I) g₀ 0 2 j T')
  have hle : (1 - s) * ‖iteratedCovGrad (I := I) g₀ 0 2 j T'‖ +
      s * ‖iteratedCovGrad (I := I) g₀ 0 2 j T‖ ≤
      ‖iteratedCovGrad (I := I) g₀ 0 2 j T'‖ +
        ‖iteratedCovGrad (I := I) g₀ 0 2 j T‖ := by
    nlinarith [mul_nonneg hs0 hT'_nn, mul_nonneg h1ms hT_nn]
  have hP2 : ‖iteratedCovGrad (I := I) g₀ 0 2 j
      (convexPerturbation (I := I) g₀ T T' s)‖ ^ 2 ≤
      (‖iteratedCovGrad (I := I) g₀ 0 2 j T'‖ +
        ‖iteratedCovGrad (I := I) g₀ 0 2 j T‖) ^ 2 :=
    pow_le_pow_left₀ hnn (le_trans hnorm hle) 2
  nlinarith [hP2, sq_nonneg (‖iteratedCovGrad (I := I) g₀ 0 2 j T'‖ -
    ‖iteratedCovGrad (I := I) g₀ 0 2 j T‖)]

theorem linearizedRicciOrderZeroBaseCoeff_metricPerturbationPath_jetL2_perOrder_topOrderSeparated
    (g₀ : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ Ktop : ℝ, 0 ≤ Ktop ∧ ∃ Kc : ℕ → ℝ, (∀ i, 0 ≤ Kc i) ∧
      ∀ (T T' : SmoothCcTensor g₀ 0 2)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀)
        (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
        {δ' : ℝ} (_hδ'_le : δ' ≤ δ₀)
        (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ'),
        (∀ j : ℕ, j ≤ a + 2 → ‖iteratedCovGrad (I := I) g₀ 0 2 j T‖ ≤ R) →
        (∀ j : ℕ, j ≤ a + 2 → ‖iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ≤ R) →
        ∀ (i : ℕ), ∀ (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 →
          ∃ Hd : SmoothCcTensor g₀ 2 (2 + i),
            (∀ x : M,
              riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x (Hd.toSection x) ≤
                Ktop * (riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (i + 2)) x
                    ((iteratedCovGrad (I := I) g₀ 0 2 (i + 2) T).toSection x) +
                  riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (i + 2)) x
                    ((iteratedCovGrad (I := I) g₀ 0 2 (i + 2) T').toSection x))) ∧
            ‖Hd‖ ^ 2 ≤ Ktop * (‖iteratedCovGrad (I := I) g₀ 0 2 (i + 2) T‖ ^ 2 +
              ‖iteratedCovGrad (I := I) g₀ 0 2 (i + 2) T'‖ ^ 2) ∧
            ‖iteratedCovGrad (I := I) g₀ 2 2 i
                (linearizedRicciOrderZeroBaseCoeff (I := I) g₀ T T' hδ hδ' s) - Hd‖ ^ 2 ≤
              Kc i * (1 + ∑ j ∈ Finset.range (i + 2),
                (‖iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2 +
                  ‖iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ^ 2)) := by
  classical
  obtain ⟨Kt, hKt_nn, Kc, hKc_nn, hgen⟩ :=
    ricciOrderZeroBaseCoeff_perOrder_l2_topOrderSeparated (I := I) (M := M) g₀ a
      ha_super hR hδ₀
  refine ⟨2 * Kt, by linarith, ?_⟩
  refine ⟨fun i => 2 * Kc i, fun i => by have := hKc_nn i; linarith, ?_⟩
  intro T T' δ hδ_le hδ δ' hδ'_le hδ' hTball hT'ball i s hs
  obtain ⟨htie, hδP_le, hδP, hPball⟩ :=
    metricPerturbationPath_bounds hδ₀ hδ_le hδ'_le hδ hδ' hTball hT'ball hs
  obtain ⟨Hd, hpt, hL2h, hres⟩ := hgen (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
    (convexPerturbation (I := I) g₀ T T' s) hδP_le hδP htie hPball i
  refine ⟨Hd, ?_, ?_, ?_⟩
  · intro x
    refine le_trans (hpt x) ?_
    have hsplit := tsmConvex_riemannianFiberNormSq_le (I := I) (M := M) g₀ T T' hs (i + 2) x
    calc Kt * riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (i + 2)) x
          ((iteratedCovGrad (I := I) g₀ 0 2 (i + 2)
            (convexPerturbation (I := I) g₀ T T' s)).toSection x)
        ≤ Kt * (2 * riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (i + 2)) x
            ((iteratedCovGrad (I := I) g₀ 0 2 (i + 2) T).toSection x) +
          2 * riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (i + 2)) x
            ((iteratedCovGrad (I := I) g₀ 0 2 (i + 2) T').toSection x)) :=
          mul_le_mul_of_nonneg_left hsplit hKt_nn
      _ = 2 * Kt * (riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (i + 2)) x
            ((iteratedCovGrad (I := I) g₀ 0 2 (i + 2) T).toSection x) +
          riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (i + 2)) x
            ((iteratedCovGrad (I := I) g₀ 0 2 (i + 2) T').toSection x)) := by ring
  · refine le_trans hL2h ?_
    have hsplit := tsmConvex_normSq_le (I := I) (M := M) g₀ T T' hs (i + 2)
    calc Kt * ‖iteratedCovGrad (I := I) g₀ 0 2 (i + 2)
          (convexPerturbation (I := I) g₀ T T' s)‖ ^ 2
        ≤ Kt * (2 * ‖iteratedCovGrad (I := I) g₀ 0 2 (i + 2) T‖ ^ 2 +
            2 * ‖iteratedCovGrad (I := I) g₀ 0 2 (i + 2) T'‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hsplit hKt_nn
      _ = 2 * Kt * (‖iteratedCovGrad (I := I) g₀ 0 2 (i + 2) T‖ ^ 2 +
            ‖iteratedCovGrad (I := I) g₀ 0 2 (i + 2) T'‖ ^ 2) := by ring
  · refine le_trans hres ?_
    have hsum : (∑ j ∈ Finset.range (i + 2),
        ‖iteratedCovGrad (I := I) g₀ 0 2 j
          (convexPerturbation (I := I) g₀ T T' s)‖ ^ 2) ≤
        ∑ j ∈ Finset.range (i + 2),
          (2 * ‖iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2 +
            2 * ‖iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ^ 2) :=
      Finset.sum_le_sum (fun j _ => tsmConvex_normSq_le (I := I) (M := M) g₀ T T' hs j)
    have hKc_i := hKc_nn i
    have hsum2 : (∑ j ∈ Finset.range (i + 2),
        (2 * ‖iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2 +
          2 * ‖iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ^ 2)) =
        2 * ∑ j ∈ Finset.range (i + 2),
          (‖iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2 +
            ‖iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ^ 2) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun j _ => by ring)
    have hsum_nn : (0 : ℝ) ≤ ∑ j ∈ Finset.range (i + 2),
        (‖iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2 +
          ‖iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ^ 2) :=
      Finset.sum_nonneg (fun j _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
    calc Kc i * (1 + ∑ j ∈ Finset.range (i + 2),
          ‖iteratedCovGrad (I := I) g₀ 0 2 j
            (convexPerturbation (I := I) g₀ T T' s)‖ ^ 2)
        ≤ Kc i * (1 + 2 * ∑ j ∈ Finset.range (i + 2),
            (‖iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2 +
              ‖iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ^ 2)) := by
          refine mul_le_mul_of_nonneg_left ?_ hKc_i
          rw [← hsum2]
          linarith [hsum]
      _ ≤ 2 * Kc i * (1 + ∑ j ∈ Finset.range (i + 2),
            (‖iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2 +
              ‖iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ^ 2)) := by
          nlinarith only [hKc_i, hsum_nn]

theorem linearizedRicciFirstOrderBaseCoeff_metricPerturbationPath_jetL2_perOrder_topOrderSeparated
    (g₀ : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ Ktop : ℝ, 0 ≤ Ktop ∧ ∃ Kc : ℕ → ℝ, (∀ i, 0 ≤ Kc i) ∧
      ∀ (T T' : SmoothCcTensor g₀ 0 2)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀)
        (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
        {δ' : ℝ} (_hδ'_le : δ' ≤ δ₀)
        (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ'),
        (∀ j : ℕ, j ≤ a + 2 → ‖iteratedCovGrad (I := I) g₀ 0 2 j T‖ ≤ R) →
        (∀ j : ℕ, j ≤ a + 2 → ‖iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ≤ R) →
        ∀ (i : ℕ), i ≤ a → ∀ (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 →
          ∃ Hd : SmoothCcTensor g₀ 3 (2 + i),
            (∀ x : M,
              riemannianFiberNormSq (I := I) (M := M) g₀ 3 (2 + i) x (Hd.toSection x) ≤
                Ktop * (riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (i + 1)) x
                    ((iteratedCovGrad (I := I) g₀ 0 2 (i + 1) T).toSection x) +
                  riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (i + 1)) x
                    ((iteratedCovGrad (I := I) g₀ 0 2 (i + 1) T').toSection x))) ∧
            ‖Hd‖ ^ 2 ≤ Ktop * (‖iteratedCovGrad (I := I) g₀ 0 2 (i + 1) T‖ ^ 2 +
              ‖iteratedCovGrad (I := I) g₀ 0 2 (i + 1) T'‖ ^ 2) ∧
            ‖iteratedCovGrad (I := I) g₀ 3 2 i
                (linearizedRicciFirstOrderBaseCoeff (I := I) g₀ T T' hδ hδ' s) - Hd‖ ^ 2 ≤
              Kc i * (1 + ∑ j ∈ Finset.range (i + 1),
                (‖iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2 +
                  ‖iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ^ 2)) := by
  classical
  obtain ⟨Kt, hKt_nn, Kc, hKc_nn, hgen⟩ :=
    ricciFirstOrderKoszulCoeff_perOrder_l2_topOrderSeparated_up_to_order (I := I) (M := M) g₀ a
      ha_super hR hδ₀
  refine ⟨2 * Kt, by linarith, ?_⟩
  refine ⟨fun i => 2 * Kc i, fun i => by have := hKc_nn i; linarith, ?_⟩
  intro T T' δ hδ_le hδ δ' hδ'_le hδ' hTball hT'ball i hi s hs
  obtain ⟨htie, hδP_le, hδP, hPball⟩ :=
    metricPerturbationPath_bounds hδ₀ hδ_le hδ'_le hδ hδ' hTball hT'ball hs
  obtain ⟨Hd, hpt, hL2h, hres⟩ := hgen (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
    (convexPerturbation (I := I) g₀ T T' s) hδP_le hδP htie hPball i hi
  refine ⟨Hd, ?_, ?_, ?_⟩
  · intro x
    refine le_trans (hpt x) ?_
    have hsplit := tsmConvex_riemannianFiberNormSq_le (I := I) (M := M) g₀ T T' hs (i + 1) x
    calc Kt * riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (i + 1)) x
          ((iteratedCovGrad (I := I) g₀ 0 2 (i + 1)
            (convexPerturbation (I := I) g₀ T T' s)).toSection x)
        ≤ Kt * (2 * riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (i + 1)) x
            ((iteratedCovGrad (I := I) g₀ 0 2 (i + 1) T).toSection x) +
          2 * riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (i + 1)) x
            ((iteratedCovGrad (I := I) g₀ 0 2 (i + 1) T').toSection x)) :=
          mul_le_mul_of_nonneg_left hsplit hKt_nn
      _ = 2 * Kt * (riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (i + 1)) x
            ((iteratedCovGrad (I := I) g₀ 0 2 (i + 1) T).toSection x) +
          riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (i + 1)) x
            ((iteratedCovGrad (I := I) g₀ 0 2 (i + 1) T').toSection x)) := by ring
  · refine le_trans hL2h ?_
    have hsplit := tsmConvex_normSq_le (I := I) (M := M) g₀ T T' hs (i + 1)
    calc Kt * ‖iteratedCovGrad (I := I) g₀ 0 2 (i + 1)
          (convexPerturbation (I := I) g₀ T T' s)‖ ^ 2
        ≤ Kt * (2 * ‖iteratedCovGrad (I := I) g₀ 0 2 (i + 1) T‖ ^ 2 +
            2 * ‖iteratedCovGrad (I := I) g₀ 0 2 (i + 1) T'‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hsplit hKt_nn
      _ = 2 * Kt * (‖iteratedCovGrad (I := I) g₀ 0 2 (i + 1) T‖ ^ 2 +
            ‖iteratedCovGrad (I := I) g₀ 0 2 (i + 1) T'‖ ^ 2) := by ring
  · refine le_trans hres ?_
    have hsum : (∑ j ∈ Finset.range (i + 1),
        ‖iteratedCovGrad (I := I) g₀ 0 2 j
          (convexPerturbation (I := I) g₀ T T' s)‖ ^ 2) ≤
        ∑ j ∈ Finset.range (i + 1),
          (2 * ‖iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2 +
            2 * ‖iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ^ 2) :=
      Finset.sum_le_sum (fun j _ => tsmConvex_normSq_le (I := I) (M := M) g₀ T T' hs j)
    have hKc_i := hKc_nn i
    have hsum2 : (∑ j ∈ Finset.range (i + 1),
        (2 * ‖iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2 +
          2 * ‖iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ^ 2)) =
        2 * ∑ j ∈ Finset.range (i + 1),
          (‖iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2 +
            ‖iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ^ 2) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun j _ => by ring)
    have hsum_nn : (0 : ℝ) ≤ ∑ j ∈ Finset.range (i + 1),
        (‖iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2 +
          ‖iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ^ 2) :=
      Finset.sum_nonneg (fun j _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
    calc Kc i * (1 + ∑ j ∈ Finset.range (i + 1),
          ‖iteratedCovGrad (I := I) g₀ 0 2 j
            (convexPerturbation (I := I) g₀ T T' s)‖ ^ 2)
        ≤ Kc i * (1 + 2 * ∑ j ∈ Finset.range (i + 1),
            (‖iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2 +
              ‖iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ^ 2)) := by
          refine mul_le_mul_of_nonneg_left ?_ hKc_i
          rw [← hsum2]
          linarith [hsum]
      _ ≤ 2 * Kc i * (1 + ∑ j ∈ Finset.range (i + 1),
            (‖iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2 +
              ‖iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ^ 2)) := by
          nlinarith only [hKc_i, hsum_nn]

theorem linearizedRicciFirstOrderBaseCoeff_metricPerturbationPath_jetL2_perOrder_topOrderSeparated_allOrders
    (g₀ : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ Ktop : ℝ, 0 ≤ Ktop ∧ ∃ Kc : ℕ → ℝ, (∀ i, 0 ≤ Kc i) ∧ ∃ Kleak : ℝ, 0 ≤ Kleak ∧
      ∀ (T T' : SmoothCcTensor g₀ 0 2)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀)
        (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
        {δ' : ℝ} (_hδ'_le : δ' ≤ δ₀)
        (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ'),
        (∀ j : ℕ, j ≤ a + 2 → ‖iteratedCovGrad (I := I) g₀ 0 2 j T‖ ≤ R) →
        (∀ j : ℕ, j ≤ a + 2 → ‖iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ≤ R) →
        ∀ (i : ℕ), ∀ (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 →
          ∃ Hd : SmoothCcTensor g₀ 3 (2 + i),
            (∀ x : M,
              riemannianFiberNormSq (I := I) (M := M) g₀ 3 (2 + i) x (Hd.toSection x) ≤
                Ktop * (riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (i + 1)) x
                    ((iteratedCovGrad (I := I) g₀ 0 2 (i + 1) T).toSection x) +
                  riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (i + 1)) x
                    ((iteratedCovGrad (I := I) g₀ 0 2 (i + 1) T').toSection x))) ∧
            ‖Hd‖ ^ 2 ≤ Ktop * (‖iteratedCovGrad (I := I) g₀ 0 2 (i + 1) T‖ ^ 2 +
              ‖iteratedCovGrad (I := I) g₀ 0 2 (i + 1) T'‖ ^ 2) ∧
            ‖iteratedCovGrad (I := I) g₀ 3 2 i
                (linearizedRicciFirstOrderBaseCoeff (I := I) g₀ T T' hδ hδ' s) - Hd‖ ^ 2 ≤
              Kc i * (1 + ∑ j ∈ Finset.range (i + 1),
                (‖iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2 +
                  ‖iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ^ 2)) +
                Kleak * (‖iteratedCovGrad (I := I) g₀ 0 2 (i + 1) T‖ ^ 2 +
                  ‖iteratedCovGrad (I := I) g₀ 0 2 (i + 1) T'‖ ^ 2) := by
  classical
  obtain ⟨Kt, hKt_nn, Kc, hKc_nn, Kleak, hKleak_nn, hgen⟩ :=
    ricciFirstOrderKoszulCoeff_perOrder_l2_topOrderSeparated_all_orders_with_top_order_leak (I := I) (M := M) g₀ a
      ha_super hR hδ₀
  refine ⟨2 * Kt, by linarith, ?_⟩
  refine ⟨fun i => 2 * Kc i, fun i => by have := hKc_nn i; linarith, 2 * Kleak,
    by linarith, ?_⟩
  intro T T' δ hδ_le hδ δ' hδ'_le hδ' hTball hT'ball i s hs
  obtain ⟨htie, hδP_le, hδP, hPball⟩ :=
    metricPerturbationPath_bounds hδ₀ hδ_le hδ'_le hδ hδ' hTball hT'ball hs
  obtain ⟨Hd, hpt, hL2h, hres⟩ := hgen (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
    (convexPerturbation (I := I) g₀ T T' s) hδP_le hδP htie hPball i
  refine ⟨Hd, ?_, ?_, ?_⟩
  · intro x
    refine le_trans (hpt x) ?_
    have hsplit := tsmConvex_riemannianFiberNormSq_le (I := I) (M := M) g₀ T T' hs (i + 1) x
    calc Kt * riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (i + 1)) x
          ((iteratedCovGrad (I := I) g₀ 0 2 (i + 1)
            (convexPerturbation (I := I) g₀ T T' s)).toSection x)
        ≤ Kt * (2 * riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (i + 1)) x
            ((iteratedCovGrad (I := I) g₀ 0 2 (i + 1) T).toSection x) +
          2 * riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (i + 1)) x
            ((iteratedCovGrad (I := I) g₀ 0 2 (i + 1) T').toSection x)) :=
          mul_le_mul_of_nonneg_left hsplit hKt_nn
      _ = 2 * Kt * (riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (i + 1)) x
            ((iteratedCovGrad (I := I) g₀ 0 2 (i + 1) T).toSection x) +
          riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (i + 1)) x
            ((iteratedCovGrad (I := I) g₀ 0 2 (i + 1) T').toSection x)) := by ring
  · refine le_trans hL2h ?_
    have hsplit := tsmConvex_normSq_le (I := I) (M := M) g₀ T T' hs (i + 1)
    calc Kt * ‖iteratedCovGrad (I := I) g₀ 0 2 (i + 1)
          (convexPerturbation (I := I) g₀ T T' s)‖ ^ 2
        ≤ Kt * (2 * ‖iteratedCovGrad (I := I) g₀ 0 2 (i + 1) T‖ ^ 2 +
            2 * ‖iteratedCovGrad (I := I) g₀ 0 2 (i + 1) T'‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hsplit hKt_nn
      _ = 2 * Kt * (‖iteratedCovGrad (I := I) g₀ 0 2 (i + 1) T‖ ^ 2 +
            ‖iteratedCovGrad (I := I) g₀ 0 2 (i + 1) T'‖ ^ 2) := by ring
  · refine le_trans hres ?_
    have hsum : (∑ j ∈ Finset.range (i + 1),
        ‖iteratedCovGrad (I := I) g₀ 0 2 j
          (convexPerturbation (I := I) g₀ T T' s)‖ ^ 2) ≤
        ∑ j ∈ Finset.range (i + 1),
          (2 * ‖iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2 +
            2 * ‖iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ^ 2) :=
      Finset.sum_le_sum (fun j _ => tsmConvex_normSq_le (I := I) (M := M) g₀ T T' hs j)
    have hleak : ‖iteratedCovGrad (I := I) g₀ 0 2 (i + 1)
        (convexPerturbation (I := I) g₀ T T' s)‖ ^ 2 ≤
        2 * ‖iteratedCovGrad (I := I) g₀ 0 2 (i + 1) T‖ ^ 2 +
          2 * ‖iteratedCovGrad (I := I) g₀ 0 2 (i + 1) T'‖ ^ 2 :=
      tsmConvex_normSq_le (I := I) (M := M) g₀ T T' hs (i + 1)
    have hKc_i := hKc_nn i
    have hsum2 : (∑ j ∈ Finset.range (i + 1),
        (2 * ‖iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2 +
          2 * ‖iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ^ 2)) =
        2 * ∑ j ∈ Finset.range (i + 1),
          (‖iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2 +
            ‖iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ^ 2) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun j _ => by ring)
    have hsum_nn : (0 : ℝ) ≤ ∑ j ∈ Finset.range (i + 1),
        (‖iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2 +
          ‖iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ^ 2) :=
      Finset.sum_nonneg (fun j _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
    have hleakT_nn : (0 : ℝ) ≤ ‖iteratedCovGrad (I := I) g₀ 0 2 (i + 1) T‖ ^ 2 +
        ‖iteratedCovGrad (I := I) g₀ 0 2 (i + 1) T'‖ ^ 2 :=
      add_nonneg (sq_nonneg _) (sq_nonneg _)
    calc Kc i * (1 + ∑ j ∈ Finset.range (i + 1),
            ‖iteratedCovGrad (I := I) g₀ 0 2 j
              (convexPerturbation (I := I) g₀ T T' s)‖ ^ 2) +
          Kleak * ‖iteratedCovGrad (I := I) g₀ 0 2 (i + 1)
            (convexPerturbation (I := I) g₀ T T' s)‖ ^ 2
        ≤ Kc i * (1 + 2 * ∑ j ∈ Finset.range (i + 1),
              (‖iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2 +
                ‖iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ^ 2)) +
            Kleak * (2 * ‖iteratedCovGrad (I := I) g₀ 0 2 (i + 1) T‖ ^ 2 +
              2 * ‖iteratedCovGrad (I := I) g₀ 0 2 (i + 1) T'‖ ^ 2) := by
          refine add_le_add (mul_le_mul_of_nonneg_left ?_ hKc_i)
            (mul_le_mul_of_nonneg_left hleak hKleak_nn)
          rw [← hsum2]
          linarith [hsum]
      _ ≤ 2 * Kc i * (1 + ∑ j ∈ Finset.range (i + 1),
              (‖iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2 +
                ‖iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ^ 2)) +
            2 * Kleak * (‖iteratedCovGrad (I := I) g₀ 0 2 (i + 1) T‖ ^ 2 +
              ‖iteratedCovGrad (I := I) g₀ 0 2 (i + 1) T'‖ ^ 2) := by
          nlinarith only [hKc_i, hsum_nn, hKleak_nn, hleakT_nn]

end TopOrderSeparatedMetricPerturbationPath

end DifferentialGeometry.Analysis.Sobolev

end
