/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.RicciDeTurckPairing.CoefficientBounds
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Coefficients.JetBounds
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.RicciDeTurckPairing.DeTurckLieInsertionCorrection
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Coefficients.ConnectionInsertionFirstOrderBounds
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.TensorHilbert.CovariantJet.Naturality
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.TensorHilbert.LieCorrection.ZeroOrder.ReindexedPureTraceCovariantJet

open DifferentialGeometry.Analysis.Sobolev
  (exists_operatorFieldComposition_jet_estimates covariantJetNormSq_add_le_sq
    covariantJetNormSq_slotExtendIter_le covariantJetNormSq_slotExtendIter_le_sq
    covariantJetNormSq_slotInsertEndoCc_symmRaiseEndo_le)

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.Connection
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert
open DifferentialGeometry.Analysis.Sobolev
  (covariantJetNormSq covariantJetNormSq_add_le covariantJetNormSq_domDomCongrSection
    covariantJetNormSq_nonneg covariantJetNormSq_reindexCoefficientInputSlots
    covariantJetNormSq_rsDomDomCongrSection covariantJetNormSq_smul domDomCongrSection_sub
    rsDomDomCongr_sub covariantJetNormSq_zero)
open DifferentialGeometry.Analysis.Sobolev
  (deTurckLieConnectionDifferenceDerivCoeffField
    deTurckLieConnectionDifferenceDerivCoeffField_add_deTurckLieCovariantDerivativeInsertionField
    deTurckLieCovariantDerivativeInsertionField metricConnectionDifferenceLoweredCoefficient
    rsDomDomCongrSection bilinearConnectionDifferenceLoweredCoefficient
    bilinearConnectionDifferenceLoweredCoefficient_sub metricConnectionDifferenceLoweredCoefficient_add
    covariantJetNormSq_metricConnectionDifferenceLoweredCoefficient_self_le)
open DifferentialGeometry.Analysis.Spectral
  (cometricDoublePairTraceCoefficient pairTracePermutation reindexedPureTrace
    ccOperatorFieldComp operatorFieldComposition_sub_left operatorFieldComposition_sub_right ccTensorToHs
    ccTensorToHs_smul metricComparisonEndomorphismField hs2_low2 lieCorrectionZeroMixedConnection
    lieCorrectionZeroInsertion lieCorrectionZeroField lieCorrectionZero_decomp slotExtend slotExtendIter
    slotExtend_sub ccTensor02Symm_eq_self)
open DifferentialGeometry.Analysis.Spectral.LieCorrectionZeroFiberOperators
  (lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoThreeOne
    lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne
    lieCorrectionZeroMixedConnectionPermutationCycleZeroOneFour)
open DifferentialGeometry.Geometry.Connection (slotInsertEndoCc slotInsertEndoCc_sub)
open DifferentialGeometry.PDE.DeTurck.RicciLinearization
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open LieCorrectionZeroFiberOperators
open RicciDeTurckPairing

variable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

private noncomputable def backgroundConnectionDifferenceLowering
    (g gm gB : SmoothRiemannianMetric I M) : SmoothCcTensor g 0 3 :=
  metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g gm gB -
    metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g gm g

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
omit [SigmaCompactSpace M] in
private theorem backgroundConnectionDifferenceLowering_sub
    (g gT gU gB : SmoothRiemannianMetric I M)
    (T U : SmoothCcTensor g 0 2)
    (hTtie : ∀ (x : M) (u v : TangentSpace I x),
      gT.inner x u v =
        g.inner x u v + ccTensorBilinSymm (I := I) g T x u v)
    (hUtie : ∀ (x : M) (u v : TangentSpace I x),
      gU.inner x u v =
        g.inner x u v + ccTensorBilinSymm (I := I) g U x u v) :
    backgroundConnectionDifferenceLowering (I := I) (M := M) g gT gB -
        backgroundConnectionDifferenceLowering (I := I) (M := M) g gU gB =
      bilinearConnectionDifferenceLoweredCoefficient (I := I) (M := M) g (T - U) g gB := by
  unfold backgroundConnectionDifferenceLowering
  rw [metricConnectionDifferenceLoweredCoefficient_add (I := I) (M := M) g gT gB T hTtie,
    metricConnectionDifferenceLoweredCoefficient_add (I := I) (M := M) g gU gB U hUtie,
    bilinearConnectionDifferenceLoweredCoefficient_sub (I := I) (M := M) g T U g gB]
  module

private noncomputable def backgroundMixedConnectionHalf
    (g gm gB : SmoothRiemannianMetric I M)
    (σ : Equiv.Perm (Fin 4)) : SmoothCcTensor g 2 2 :=
  ccOperatorFieldComp (I := I) (M := M) g 2 4 2
    (reindexedPureTrace g gm 2 σ)
    (ccOperatorFieldComp (I := I) (M := M) g 2 6 4
      (reindexedPureTrace g gm 4 lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoThreeOne)
      (ccOperatorFieldComp (I := I) (M := M) g 2 3 6
        (slotExtendIter (I := I) (M := M) g 0 3 3
          (backgroundConnectionDifferenceLowering (I := I) (M := M) g gm gB))
        (ccOperatorFieldComp (I := I) (M := M) g 2 5 3
          (reindexedPureTrace g gm 3 lieCorrectionZeroMixedConnectionPermutationCycleZeroOneFour)
          (slotExtendIter (I := I) (M := M) g 0 3 2
            (metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g gm g)))))

omit [I.Boundaryless] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] in
private theorem backgroundMixedConnectionHalf_sub
    (g gm gB : SmoothRiemannianMetric I M)
    (σ : Equiv.Perm (Fin 4)) :
    lieCorrectionZeroMixedConnectionHalfExpansion (I := I) (M := M) g gm gB σ -
        lieCorrectionZeroMixedConnectionHalfExpansion (I := I) (M := M) g gm g σ =
      backgroundMixedConnectionHalf (I := I) (M := M) g gm gB σ := by
  unfold lieCorrectionZeroMixedConnectionHalfExpansion backgroundMixedConnectionHalf backgroundConnectionDifferenceLowering
  rw [← operatorFieldComposition_sub_right, ← operatorFieldComposition_sub_right,
    ← operatorFieldComposition_sub_left, ← DifferentialGeometry.Analysis.Spectral.slotExtendIter_sub]

omit [I.Boundaryless] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] in
private theorem lieCorrectionZeroMixedConnection_backgroundDifference_eq
    (g gm gB : SmoothRiemannianMetric I M) :
    lieCorrectionZeroMixedConnection (I := I) (M := M) g gm gB -
        lieCorrectionZeroMixedConnection (I := I) (M := M) g gm g =
      (2 : ℝ) •
        (backgroundMixedConnectionHalf (I := I) (M := M) g gm gB lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne +
          backgroundMixedConnectionHalf (I := I) (M := M) g gm gB
            (lieCorrectionZeroMixedConnectionTraceOutputSwapPermutation * lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne)) := by
  rw [lieCorrectionZeroMixedConnection_eq_expansion (I := I) (M := M) g gm gB,
    lieCorrectionZeroMixedConnection_eq_expansion (I := I) (M := M) g gm g]
  have h0 := backgroundMixedConnectionHalf_sub (I := I) (M := M) g gm gB lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne
  have h1 := backgroundMixedConnectionHalf_sub (I := I) (M := M) g gm gB
    (lieCorrectionZeroMixedConnectionTraceOutputSwapPermutation * lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne)
  simp only [lieCorrectionZeroMixedConnectionExpansion]
  rw [show
      (2 : ℝ) •
          (lieCorrectionZeroMixedConnectionHalfExpansion (I := I) (M := M) g gm gB lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne +
            lieCorrectionZeroMixedConnectionHalfExpansion (I := I) (M := M) g gm gB
              (lieCorrectionZeroMixedConnectionTraceOutputSwapPermutation * lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne)) -
        (2 : ℝ) •
          (lieCorrectionZeroMixedConnectionHalfExpansion (I := I) (M := M) g gm g lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne +
            lieCorrectionZeroMixedConnectionHalfExpansion (I := I) (M := M) g gm g
              (lieCorrectionZeroMixedConnectionTraceOutputSwapPermutation * lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne)) =
        (2 : ℝ) •
          ((lieCorrectionZeroMixedConnectionHalfExpansion (I := I) (M := M) g gm gB lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne -
              lieCorrectionZeroMixedConnectionHalfExpansion (I := I) (M := M) g gm g lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne) +
            (lieCorrectionZeroMixedConnectionHalfExpansion (I := I) (M := M) g gm gB
                (lieCorrectionZeroMixedConnectionTraceOutputSwapPermutation * lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne) -
              lieCorrectionZeroMixedConnectionHalfExpansion (I := I) (M := M) g gm g
                (lieCorrectionZeroMixedConnectionTraceOutputSwapPermutation * lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne))) by module,
    h0, h1]

omit [NeZero (Module.finrank ℝ E)] in
private theorem exists_backgroundConnectionDifferenceLowering_pairing_secondOrder_bound
    (hDim : Module.finrank ℝ E = 3)
    (g gB : SmoothRiemannianMetric I M) :
    ∃ B : ℝ → ℝ, ∃ C : ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B R) ∧ 0 ≤ C ∧
      (∀ (gT : SmoothRiemannianMetric I M)
        (T : SmoothCcTensor g 0 2)
        (_hTtie : ∀ (x : M) (u v : TangentSpace I x),
          gT.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g T x u v)
        (R : ℝ), 0 ≤ R →
        covariantJetNormSq (I := I) (M := M) g 2 T ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2
            (backgroundConnectionDifferenceLowering (I := I) (M := M) g gT gB) ≤ (B R) ^ 2) ∧
      (∀ (gT gU : SmoothRiemannianMetric I M)
        (T U : SmoothCcTensor g 0 2)
        (_hTtie : ∀ (x : M) (u v : TangentSpace I x),
          gT.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g T x u v)
        (_hUtie : ∀ (x : M) (u v : TangentSpace I x),
          gU.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g U x u v)
        (D : ℝ), 0 ≤ D →
        covariantJetNormSq (I := I) (M := M) g 2 (T - U) ≤ D ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2
            (backgroundConnectionDifferenceLowering (I := I) (M := M) g gT gB -
              backgroundConnectionDifferenceLowering (I := I) (M := M) g gU gB) ≤ (C * D) ^ 2) := by
  obtain ⟨B, hB, hone⟩ := kappaDiff_h2 (I := I) (M := M) hDim g gB
  obtain ⟨C, hC, hpair⟩ := pbLow_h2_mul (I := I) (M := M) hDim g gB
  refine ⟨B, C, hB, hC, ?_, ?_⟩
  · intro gT T hTtie R hR hT
    have hraw := hone gT T hTtie R hR (by
      simpa only [covariantJetNormSq, Nat.reduceAdd] using hT)
    have heq :
        backgroundConnectionDifferenceLowering (I := I) (M := M) g gT gB =
          -(metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g gT g -
            metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g gT gB) := by
      unfold backgroundConnectionDifferenceLowering
      module
    rw [heq, show -(metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g gT g -
        metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g gT gB) =
          (-1 : ℝ) • (metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g gT g -
            metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g gT gB) by simp,
      covariantJetNormSq_smul]
    norm_num
    simpa only [covariantJetNormSq, Nat.reduceAdd] using hraw
  · intro gT gU T U hTtie hUtie D hD hTU
    rw [backgroundConnectionDifferenceLowering_sub (I := I) (M := M) g gT gU gB T U hTtie hUtie]
    exact hpair (T - U) D hD (by
      simpa only [covariantJetNormSq, Nat.reduceAdd] using hTU)

private theorem exists_backgroundMixedConnectionHalf_jet_bound
    (hDim : Module.finrank ℝ E = 3)
    (g gB : SmoothRiemannianMetric I M) {m : ℕ} (hm : m = 1 ∨ m = 2) :
    ∃ ρ B0 B1 : ℝ,
      0 < ρ ∧ 0 ≤ B0 ∧ 0 ≤ B1 ∧
      ∀ (σ : Equiv.Perm (Fin 4))
        (T U : SmoothCcTensor g 0 2)
        (gT gU : SmoothRiemannianMetric I M),
        (∀ (x : M) (u v : TangentSpace I x),
          gT.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g T x u v) →
        (∀ (x : M) (u v : TangentSpace I x),
          gU.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g U x u v) →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ ρ →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ ≤ ρ →
        ∀ (A D : ℝ), 0 ≤ A → 0 ≤ D →
        covariantJetNormSq (I := I) (M := M) g (m + 1) T ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g (m + 1) (T - U) ≤ D ^ 2 →
        covariantJetNormSq (I := I) (M := M) g m
            (backgroundMixedConnectionHalf (I := I) (M := M) g gT gB σ -
              backgroundMixedConnectionHalf (I := I) (M := M) g gU gB σ) ≤
          (B0 * D + B1 * A *
            ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (T - U)‖) ^ 2 := by
  obtain ⟨ρ2p, hρ2p, traceBounds⟩ := pureTrace_h2_bounds hDim g
  obtain ⟨Ct2, Bt2, hCt2, hBt2, hp2, hb2⟩ := traceBounds 2
  obtain ⟨Ct3, Bt3, hCt3, hBt3, hp3, hb3⟩ := traceBounds 3
  obtain ⟨Ct4, Bt4, hCt4, hBt4, hp4, hb4⟩ := traceBounds 4
  obtain ⟨Kb, Cb, hKb, hCb, hkOne, hkPair⟩ :=
    exists_backgroundConnectionDifferenceLowering_pairing_secondOrder_bound (I := I) (M := M) hDim g gB
  obtain ⟨Ch, hCh, hhs⟩ := hs2_low2 (I := I) (M := M) g 2
  obtain ⟨O2, hO2, hone2, hpair2⟩ :=
    exists_operatorFieldComposition_jet_estimates hDim g 2 4 2 hm
  obtain ⟨O4, hO4, hone4, hpair4⟩ :=
    exists_operatorFieldComposition_jet_estimates hDim g 2 6 4 hm
  obtain ⟨Ok, hOk, honek, hpairk⟩ :=
    exists_operatorFieldComposition_jet_estimates hDim g 2 3 6 hm
  obtain ⟨O3, hO3, hone3, hpair3⟩ :=
    exists_operatorFieldComposition_jet_estimates hDim g 2 5 3 hm
  let sf2 : ℝ := Real.sqrt ((Module.finrank ℝ E : ℝ) ^ 2)
  let sf3 : ℝ := Real.sqrt ((Module.finrank ℝ E : ℝ) ^ 3)
  let BK : ℝ := Kb Ch
  let CK : ℝ := Cb * Ch
  let A5 : ℝ := sf2
  let D5 : ℝ := sf2
  let A4 : ℝ := O3 * Bt3 * A5
  let D40 : ℝ := O3 * Bt3 * D5
  let D41 : ℝ := O3 * Ct3 * A5
  let AK : ℝ := sf3 * BK
  let DK : ℝ := sf3 * CK
  let A3 : ℝ := Ok * AK * A4
  let D30 : ℝ := Ok * AK * D40
  let D31 : ℝ := Ok * (DK * A4 + AK * D41)
  let A2 : ℝ := O4 * Bt4 * A3
  let D20 : ℝ := O4 * Bt4 * D30
  let D21 : ℝ := O4 * (Ct4 * A3 + Bt4 * D31)
  let B0 : ℝ := O2 * Bt2 * D20
  let B1 : ℝ := O2 * (Ct2 * A2 + Bt2 * D21)
  let ρ : ℝ := min 1 ρ2p
  have hρ : 0 < ρ := lt_min zero_lt_one hρ2p
  have hBK : 0 ≤ BK := hKb Ch hCh
  have hCK : 0 ≤ CK := mul_nonneg hCb hCh
  have hsf2 : 0 ≤ sf2 := Real.sqrt_nonneg _
  have hsf3 : 0 ≤ sf3 := Real.sqrt_nonneg _
  have hA5 : 0 ≤ A5 := by dsimp only [A5]; positivity
  have hD5 : 0 ≤ D5 := by dsimp only [D5]; positivity
  have hA4 : 0 ≤ A4 := by dsimp only [A4]; positivity
  have hD40 : 0 ≤ D40 := by dsimp only [D40]; positivity
  have hD41 : 0 ≤ D41 := by dsimp only [D41]; positivity
  have hAK : 0 ≤ AK := by dsimp only [AK]; positivity
  have hDK : 0 ≤ DK := by dsimp only [DK]; positivity
  have hA3 : 0 ≤ A3 := by dsimp only [A3]; positivity
  have hD30 : 0 ≤ D30 := by dsimp only [D30]; positivity
  have hD31 : 0 ≤ D31 := by dsimp only [D31]; positivity
  have hA2 : 0 ≤ A2 := by dsimp only [A2]; positivity
  have hD20 : 0 ≤ D20 := by dsimp only [D20]; positivity
  have hD21 : 0 ≤ D21 := by dsimp only [D21]; positivity
  have hB0 : 0 ≤ B0 := by dsimp only [B0]; positivity
  have hB1 : 0 ≤ B1 := by dsimp only [B1]; positivity
  refine ⟨ρ, B0, B1, hρ, hB0, hB1, ?_⟩
  intro σ T U gT gU hTtie hUtie hTHs hUHs A D hA hDjet hTjet hTU
  let N : ℝ :=
    ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (T - U)‖
  have hN : 0 ≤ N := norm_nonneg _
  have hρ1 : ρ ≤ 1 := min_le_left _ _
  have hTtrace := hTHs.trans (min_le_right 1 ρ2p)
  have hUtrace := hUHs.trans (min_le_right 1 ρ2p)
  have hsmall (P : SmoothCcTensor g 0 2) (hP : ‖ccTensorToHs g 2 (2 : ℝ) P‖ ≤ ρ) :
      covariantJetNormSq g 2 P ≤ Ch ^ 2 := by
    refine (hhs P).trans (pow_le_pow_left₀ (mul_nonneg hCh (norm_nonneg _)) ?_ 2)
    exact mul_le_of_le_one_right hCh (hP.trans hρ1)
  have hT2 := hsmall T hTHs
  have hU2 := hsmall U hUHs
  have hTU2 : covariantJetNormSq g 2 (T - U) ≤ (Ch * N) ^ 2 := hhs (T - U)
  let Tr2T : SmoothCcTensor g 4 2 := reindexedPureTrace g gT 2 σ
  let Tr2U : SmoothCcTensor g 4 2 := reindexedPureTrace g gU 2 σ
  let Tr3T : SmoothCcTensor g 5 3 :=
    reindexedPureTrace g gT 3 lieCorrectionZeroMixedConnectionPermutationCycleZeroOneFour
  let Tr3U : SmoothCcTensor g 5 3 :=
    reindexedPureTrace g gU 3 lieCorrectionZeroMixedConnectionPermutationCycleZeroOneFour
  let Tr4T : SmoothCcTensor g 6 4 :=
    reindexedPureTrace g gT 4 lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoThreeOne
  let Tr4U : SmoothCcTensor g 6 4 :=
    reindexedPureTrace g gU 4 lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoThreeOne
  let K0T : SmoothCcTensor g 0 3 := metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g gT g
  let K0U : SmoothCcTensor g 0 3 := metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g gU g
  let KbT : SmoothCcTensor g 0 3 := backgroundConnectionDifferenceLowering (I := I) (M := M) g gT gB
  let KbU : SmoothCcTensor g 0 3 := backgroundConnectionDifferenceLowering (I := I) (M := M) g gU gB
  let S5T : SmoothCcTensor g 2 5 :=
    slotExtendIter (I := I) (M := M) g 0 3 2 K0T
  let S5U : SmoothCcTensor g 2 5 :=
    slotExtendIter (I := I) (M := M) g 0 3 2 K0U
  let E3T : SmoothCcTensor g 3 6 :=
    slotExtendIter (I := I) (M := M) g 0 3 3 KbT
  let E3U : SmoothCcTensor g 3 6 :=
    slotExtendIter (I := I) (M := M) g 0 3 3 KbU
  let S4T : SmoothCcTensor g 2 3 :=
    ccOperatorFieldComp (I := I) (M := M) g 2 5 3 Tr3T S5T
  let S4U : SmoothCcTensor g 2 3 :=
    ccOperatorFieldComp (I := I) (M := M) g 2 5 3 Tr3U S5U
  let S3T : SmoothCcTensor g 2 6 :=
    ccOperatorFieldComp (I := I) (M := M) g 2 3 6 E3T S4T
  let S3U : SmoothCcTensor g 2 6 :=
    ccOperatorFieldComp (I := I) (M := M) g 2 3 6 E3U S4U
  let S2T : SmoothCcTensor g 2 4 :=
    ccOperatorFieldComp (I := I) (M := M) g 2 6 4 Tr4T S3T
  let S2U : SmoothCcTensor g 2 4 :=
    ccOperatorFieldComp (I := I) (M := M) g 2 6 4 Tr4U S3U
  have hTr2U : covariantJetNormSq (I := I) (M := M) g 2 Tr2U ≤ Bt2 ^ 2 := by
    rw [show Tr2U = reindexedPureTrace g gU 2 σ by rfl, covariantJetNormSq_reindexedPureTrace]
    exact hb2 U gU hUtie hUtrace
  have hTr2D : covariantJetNormSq (I := I) (M := M) g 2 (Tr2T - Tr2U) ≤
      (Ct2 * N) ^ 2 := by
    rw [show Tr2T - Tr2U = reindexedPureTrace g gT 2 σ -
        reindexedPureTrace g gU 2 σ by rfl, reindexedPureTrace_sub, covariantJetNormSq_reindexCoefficientInputSlots]
    simpa only [N] using hp2 T U gT gU hTtie hUtie hTtrace hUtrace
  have hTr3T : covariantJetNormSq (I := I) (M := M) g 2 Tr3T ≤ Bt3 ^ 2 := by
    rw [show Tr3T = reindexedPureTrace g gT 3
        lieCorrectionZeroMixedConnectionPermutationCycleZeroOneFour by rfl, covariantJetNormSq_reindexedPureTrace]
    exact hb3 T gT hTtie hTtrace
  have hTr3U : covariantJetNormSq (I := I) (M := M) g 2 Tr3U ≤ Bt3 ^ 2 := by
    rw [show Tr3U = reindexedPureTrace g gU 3
        lieCorrectionZeroMixedConnectionPermutationCycleZeroOneFour by rfl, covariantJetNormSq_reindexedPureTrace]
    exact hb3 U gU hUtie hUtrace
  have hTr3D : covariantJetNormSq (I := I) (M := M) g 2 (Tr3T - Tr3U) ≤
      (Ct3 * N) ^ 2 := by
    rw [show Tr3T - Tr3U = reindexedPureTrace g gT 3
        lieCorrectionZeroMixedConnectionPermutationCycleZeroOneFour - reindexedPureTrace g gU 3
          lieCorrectionZeroMixedConnectionPermutationCycleZeroOneFour by rfl, reindexedPureTrace_sub, covariantJetNormSq_reindexCoefficientInputSlots]
    simpa only [N] using hp3 T U gT gU hTtie hUtie hTtrace hUtrace
  have hTr4T : covariantJetNormSq (I := I) (M := M) g 2 Tr4T ≤ Bt4 ^ 2 := by
    rw [show Tr4T = reindexedPureTrace g gT 4
        lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoThreeOne by rfl, covariantJetNormSq_reindexedPureTrace]
    exact hb4 T gT hTtie hTtrace
  have hTr4U : covariantJetNormSq (I := I) (M := M) g 2 Tr4U ≤ Bt4 ^ 2 := by
    rw [show Tr4U = reindexedPureTrace g gU 4
        lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoThreeOne by rfl, covariantJetNormSq_reindexedPureTrace]
    exact hb4 U gU hUtie hUtrace
  have hTr4D : covariantJetNormSq (I := I) (M := M) g 2 (Tr4T - Tr4U) ≤
      (Ct4 * N) ^ 2 := by
    rw [show Tr4T - Tr4U = reindexedPureTrace g gT 4
        lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoThreeOne - reindexedPureTrace g gU 4
          lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoThreeOne by rfl, reindexedPureTrace_sub, covariantJetNormSq_reindexCoefficientInputSlots]
    simpa only [N] using hp4 T U gT gU hTtie hUtie hTtrace hUtrace
  have hK0T : covariantJetNormSq g m K0T ≤ A ^ 2 :=
    (covariantJetNormSq_metricConnectionDifferenceLoweredCoefficient_self_le g gT m T hTtie).trans hTjet
  have hK0D : covariantJetNormSq g m (K0T - K0U) ≤ D ^ 2 := by
    exact (covariantJetNormSq_metricConnectionDifferenceLoweredCoefficient_self_sub_le g gT gU T U hTtie hUtie).trans hTU
  have hKbT : covariantJetNormSq (I := I) (M := M) g 2 KbT ≤ BK ^ 2 := by
    simpa only [KbT, BK] using hkOne gT T hTtie Ch hCh hT2
  have hKbU : covariantJetNormSq (I := I) (M := M) g 2 KbU ≤ BK ^ 2 := by
    simpa only [KbU, BK] using hkOne gU U hUtie Ch hCh hU2
  have hKbD : covariantJetNormSq (I := I) (M := M) g 2 (KbT - KbU) ≤
      (CK * N) ^ 2 := by
    have hk := hkPair gT gU T U hTtie hUtie (Ch * N)
      (mul_nonneg hCh hN) hTU2
    simpa only [KbT, KbU, CK, mul_assoc] using hk
  have hS5T : covariantJetNormSq g m S5T ≤ (A5 * A) ^ 2 := by
    simpa only [S5T, A5, sf2, mul_assoc] using
      covariantJetNormSq_slotExtendIter_le_sq g 0 3 2 K0T A hK0T
  have hS5D : covariantJetNormSq g m (S5T - S5U) ≤ (D5 * D) ^ 2 := by
    simpa only [S5T, S5U, DifferentialGeometry.Analysis.Spectral.slotExtendIter_sub,
      D5, sf2, mul_assoc] using
      covariantJetNormSq_slotExtendIter_le_sq g 0 3 2 (K0T - K0U) D hK0D
  have hE3T : covariantJetNormSq g 2 E3T ≤ AK ^ 2 :=
    covariantJetNormSq_slotExtendIter_le_sq g 0 3 3 KbT BK hKbT
  have hE3U : covariantJetNormSq g 2 E3U ≤ AK ^ 2 :=
    covariantJetNormSq_slotExtendIter_le_sq g 0 3 3 KbU BK hKbU
  have hE3D : covariantJetNormSq g 2 (E3T - E3U) ≤ (DK * N) ^ 2 := by
    simpa only [E3T, E3U, DifferentialGeometry.Analysis.Spectral.slotExtendIter_sub,
      DK, sf3, mul_assoc] using
      covariantJetNormSq_slotExtendIter_le_sq g 0 3 3 (KbT - KbU) (CK * N) hKbD
  have hS4T : covariantJetNormSq g m S4T ≤ (A4 * A) ^ 2 := by
    exact (hone3 Tr3T S5T Bt3 (A5 * A) hBt3 (by positivity) hTr3T hS5T).trans_eq
      (by dsimp only [A4]; ring)
  have hS4D : covariantJetNormSq g m (S4T - S4U) ≤ (D40 * D + D41 * A * N) ^ 2 := by
    exact (hpair3 Tr3T Tr3U S5T S5U (Ct3 * N) Bt3 (A5 * A) (D5 * D)
      (by positivity) hBt3 (by positivity) (by positivity)
      hTr3D hTr3U hS5T hS5D).trans_eq (by dsimp only [D40, D41]; ring)
  have hS3T : covariantJetNormSq g m S3T ≤ (A3 * A) ^ 2 := by
    exact (honek E3T S4T AK (A4 * A) hAK (by positivity) hE3T hS4T).trans_eq
      (by dsimp only [A3]; ring)
  have hS3D : covariantJetNormSq g m (S3T - S3U) ≤ (D30 * D + D31 * A * N) ^ 2 := by
    exact (hpairk E3T E3U S4T S4U (DK * N) AK (A4 * A) (D40 * D + D41 * A * N)
      (by positivity) hAK (by positivity) (by positivity)
      hE3D hE3U hS4T hS4D).trans_eq (by dsimp only [D30, D31]; ring)
  have hS2T : covariantJetNormSq g m S2T ≤ (A2 * A) ^ 2 := by
    exact (hone4 Tr4T S3T Bt4 (A3 * A) hBt4 (by positivity) hTr4T hS3T).trans_eq
      (by dsimp only [A2]; ring)
  have hS2D : covariantJetNormSq g m (S2T - S2U) ≤ (D20 * D + D21 * A * N) ^ 2 := by
    exact (hpair4 Tr4T Tr4U S3T S3U (Ct4 * N) Bt4 (A3 * A) (D30 * D + D31 * A * N)
      (by positivity) hBt4 (by positivity) (by positivity)
      hTr4D hTr4U hS3T hS3D).trans_eq (by dsimp only [D20, D21]; ring)
  have hhalfT : backgroundMixedConnectionHalf (I := I) (M := M) g gT gB σ =
      ccOperatorFieldComp (I := I) (M := M) g 2 4 2 Tr2T S2T := by rfl
  have hhalfU : backgroundMixedConnectionHalf (I := I) (M := M) g gU gB σ =
      ccOperatorFieldComp (I := I) (M := M) g 2 4 2 Tr2U S2U := by rfl
  rw [hhalfT, hhalfU]
  exact (hpair2 Tr2T Tr2U S2T S2U (Ct2 * N) Bt2 (A2 * A) (D20 * D + D21 * A * N)
    (by positivity) hBt2 (by positivity) (by positivity)
    hTr2D hTr2U hS2T hS2D).trans_eq (by dsimp only [B0, B1, N]; ring)

/-- The background correction at orders one and two uses the same chain
of trace compositions. Only the inner connection consumes an extra derivative. -/
theorem exists_lieCorrectionZeroMixedConnection_backgroundDifference_jet_bound
    (hDim : Module.finrank ℝ E = 3)
    (g gB : SmoothRiemannianMetric I M) {m : ℕ} (hm : m = 1 ∨ m = 2) :
    ∃ ρ B0 B1 : ℝ,
      0 < ρ ∧ 0 ≤ B0 ∧ 0 ≤ B1 ∧
      ∀ (gT gU : SmoothRiemannianMetric I M)
        (T U : SmoothCcTensor g 0 2),
        (∀ (x : M) (u v : TangentSpace I x),
          gT.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g T x u v) →
        (∀ (x : M) (u v : TangentSpace I x),
          gU.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g U x u v) →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ ρ →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ ≤ ρ →
        ∀ (A D : ℝ), 0 ≤ A → 0 ≤ D →
        covariantJetNormSq (I := I) (M := M) g (m + 1) T ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g (m + 1) (T - U) ≤ D ^ 2 →
        covariantJetNormSq (I := I) (M := M) g m
            ((lieCorrectionZeroMixedConnection (I := I) (M := M) g gT gB -
                lieCorrectionZeroMixedConnection (I := I) (M := M) g gT g) -
              (lieCorrectionZeroMixedConnection (I := I) (M := M) g gU gB -
                lieCorrectionZeroMixedConnection (I := I) (M := M) g gU g)) ≤
          (B0 * D +
            B1 * A * ‖ccTensorToHs (I := I) (M := M)
              g 2 (2 : ℝ) (T - U)‖) ^ 2 := by
  obtain ⟨ρ, C0, C1, hρ, hC0, hC1, hhalf⟩ :=
    exists_backgroundMixedConnectionHalf_jet_bound hDim g gB hm
  let B0 : ℝ := 4 * C0
  let B1 : ℝ := 4 * C1
  have hB0 : 0 ≤ B0 := mul_nonneg (by norm_num) hC0
  have hB1 : 0 ≤ B1 := mul_nonneg (by norm_num) hC1
  refine ⟨ρ, B0, B1, hρ, hB0, hB1, ?_⟩
  intro gT gU T U hTtie hUtie hTHs hUHs A D hA hDjet hTjet hTU
  let N : ℝ :=
    ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (T - U)‖
  let Q : ℝ := C0 * D + C1 * A * N
  have hN : 0 ≤ N := norm_nonneg _
  have hQ : 0 ≤ Q :=
    add_nonneg (mul_nonneg hC0 hDjet) (mul_nonneg (mul_nonneg hC1 hA) hN)
  let D0 : SmoothCcTensor g 2 2 :=
    backgroundMixedConnectionHalf (I := I) (M := M) g gT gB lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne -
      backgroundMixedConnectionHalf (I := I) (M := M) g gU gB lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne
  let D1 : SmoothCcTensor g 2 2 :=
    backgroundMixedConnectionHalf (I := I) (M := M) g gT gB
        (lieCorrectionZeroMixedConnectionTraceOutputSwapPermutation * lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne) -
      backgroundMixedConnectionHalf (I := I) (M := M) g gU gB
        (lieCorrectionZeroMixedConnectionTraceOutputSwapPermutation * lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne)
  have hD0 : covariantJetNormSq (I := I) (M := M) g m D0 ≤ Q ^ 2 := by
    simpa only [D0, Q, N] using hhalf lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne T U gT gU
      hTtie hUtie hTHs hUHs A D hA hDjet hTjet hTU
  have hD1 : covariantJetNormSq (I := I) (M := M) g m D1 ≤ Q ^ 2 := by
    simpa only [D1, Q, N] using
      hhalf (lieCorrectionZeroMixedConnectionTraceOutputSwapPermutation * lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne) T U gT gU
        hTtie hUtie hTHs hUHs A D hA hDjet hTjet hTU
  have hsum := covariantJetNormSq_add_le_sq g hQ hQ hD0 hD1
  have heq :
      (lieCorrectionZeroMixedConnection (I := I) (M := M) g gT gB -
          lieCorrectionZeroMixedConnection (I := I) (M := M) g gT g) -
        (lieCorrectionZeroMixedConnection (I := I) (M := M) g gU gB -
          lieCorrectionZeroMixedConnection (I := I) (M := M) g gU g) =
      (2 : ℝ) • (D0 + D1) := by
    rw [lieCorrectionZeroMixedConnection_backgroundDifference_eq (I := I) (M := M) g gT gB,
      lieCorrectionZeroMixedConnection_backgroundDifference_eq (I := I) (M := M) g gU gB]
    dsimp only [D0, D1]
    module
  rw [heq, covariantJetNormSq_smul]
  exact (mul_le_mul_of_nonneg_left hsum (sq_nonneg (2 : ℝ))).trans_eq
    (by dsimp only [B0, B1, Q, N]; ring)

private lemma four_six_sq_le_two_three_sq
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    4 * a ^ 2 + 6 * b ^ 2 ≤ (2 * a + 3 * b) ^ 2 := by
  nlinarith only [mul_nonneg ha hb, sq_nonneg b]

private lemma two_three_mul_eq
    (C A K X Y : ℝ) :
    2 * (C * A * X) + 3 * (C * Y * K) =
      (2 * C * A) * X + (3 * C * K) * Y := by
  ring

omit [NeZero (Module.finrank ℝ E)] in
private theorem deTurckLieBackgroundDifferenceLoweredCoefficient_raw_secondOrder_bound
    (hDim : Module.finrank ℝ E = 3)
    (g gB : SmoothRiemannianMetric I M) :
    ∃ P Q : ℝ, 0 ≤ P ∧ 0 ≤ Q ∧
      ∀ (gT gU : SmoothRiemannianMetric I M) (X Y : ℝ),
        0 ≤ X → 0 ≤ Y →
        covariantJetNormSq (I := I) (M := M) g 2
            (metricLoweredConnectionDifferenceCoefficient (I := I) g gT -
              metricLoweredConnectionDifferenceCoefficient (I := I) g gU) ≤ X ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2
            (deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g gT -
              deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g gU) ≤ Y ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2
            (deTurckLieBackgroundDifferenceLoweredCoefficient (I := I) (M := M) g gT gB -
              deTurckLieBackgroundDifferenceLoweredCoefficient (I := I) (M := M) g gU gB) ≤
          (P * X + Q * Y) ^ 2 := by
  obtain ⟨Ca, hCa, happ, _⟩ :=
    exists_operatorFieldComposition_jet_estimates hDim g 0 3 4 (Or.inr rfl)
  let JA : ℝ := covariantJetNormSq (I := I) (M := M) g 2
    (deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g gB)
  let JC : ℝ := covariantJetNormSq (I := I) (M := M) g 2
    (metricLoweredConnectionDifferenceCoefficient (I := I) g gB)
  let KA : ℝ := Real.sqrt JA
  let KC : ℝ := Real.sqrt JC
  let P : ℝ := 2 * Ca * KA
  let Q : ℝ := 3 * Ca * KC
  have hJA : 0 ≤ JA := covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g _
  have hJC : 0 ≤ JC := covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g _
  have hKA : 0 ≤ KA := Real.sqrt_nonneg _
  have hKC : 0 ≤ KC := Real.sqrt_nonneg _
  have hKAsq : KA ^ 2 = JA := by
    simpa only [KA] using Real.sq_sqrt hJA
  have hKCsq : KC ^ 2 = JC := by
    simpa only [KC] using Real.sq_sqrt hJC
  have hP : 0 ≤ P := mul_nonneg (mul_nonneg (by norm_num) hCa) hKA
  have hQ : 0 ≤ Q := mul_nonneg (mul_nonneg (by norm_num) hCa) hKC
  refine ⟨P, Q, hP, hQ, ?_⟩
  intro gT gU X Y hX hY hconn harm
  let X1 : SmoothCcTensor g 0 4 :=
    domDomCongrSection (I := I) g (deTurckLieBackgroundDifferencePermutations 0)
      (ccOperatorFieldComp (I := I) (M := M) g 0 3 4
        (deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g gB)
        (metricLoweredConnectionDifferenceCoefficient (I := I) g gT -
          metricLoweredConnectionDifferenceCoefficient (I := I) g gU))
  let X2 : SmoothCcTensor g 0 4 :=
    domDomCongrSection (I := I) g (deTurckLieBackgroundDifferencePermutations 1)
      (ccOperatorFieldComp (I := I) (M := M) g 0 3 4
        (deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g gT -
          deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g gU)
        (metricLoweredConnectionDifferenceCoefficient (I := I) g gB))
  let X3 : SmoothCcTensor g 0 4 :=
    domDomCongrSection (I := I) g (deTurckLieBackgroundDifferencePermutations 2)
      (ccOperatorFieldComp (I := I) (M := M) g 0 3 4
        (deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g gT -
          deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g gU)
        (metricLoweredConnectionDifferenceCoefficient (I := I) g gB))
  let a : ℝ := Ca * KA * X
  let b : ℝ := Ca * Y * KC
  have ha : 0 ≤ a := mul_nonneg (mul_nonneg hCa hKA) hX
  have hb : 0 ≤ b := mul_nonneg (mul_nonneg hCa hY) hKC
  have hX1 : covariantJetNormSq (I := I) (M := M) g 2 X1 ≤ a ^ 2 := by
    dsimp only [X1]
    rw [covariantJetNormSq_domDomCongrSection]
    exact happ _ _ KA X hKA hX (le_of_eq hKAsq.symm) hconn
  have hX2 : covariantJetNormSq (I := I) (M := M) g 2 X2 ≤ b ^ 2 := by
    dsimp only [X2]
    rw [covariantJetNormSq_domDomCongrSection]
    exact happ _ _ Y KC hY hKC harm (le_of_eq hKCsq.symm)
  have hX3 : covariantJetNormSq (I := I) (M := M) g 2 X3 ≤ b ^ 2 := by
    dsimp only [X3]
    rw [covariantJetNormSq_domDomCongrSection]
    exact happ _ _ Y KC hY hKC harm (le_of_eq hKCsq.symm)
  have h12sum := covariantJetNormSq_add_le (I := I) (M := M) g 2 ((-1 : ℝ) • X1) X2
  have h123sum := covariantJetNormSq_add_le (I := I) (M := M) g 2
    ((-1 : ℝ) • X1 + X2) X3
  have hneg : covariantJetNormSq (I := I) (M := M) g 2 ((-1 : ℝ) • X1) =
      covariantJetNormSq (I := I) (M := M) g 2 X1 := by
    rw [covariantJetNormSq_smul]
    norm_num
  have hsum : covariantJetNormSq (I := I) (M := M) g 2
      (((-1 : ℝ) • X1 + X2) + X3) ≤
        4 * covariantJetNormSq (I := I) (M := M) g 2 X1 +
          4 * covariantJetNormSq (I := I) (M := M) g 2 X2 +
          2 * covariantJetNormSq (I := I) (M := M) g 2 X3 := by
    rw [hneg] at h12sum
    calc
      covariantJetNormSq (I := I) (M := M) g 2 (((-1 : ℝ) • X1 + X2) + X3) ≤
          2 * (covariantJetNormSq (I := I) (M := M) g 2 ((-1 : ℝ) • X1 + X2) +
            covariantJetNormSq (I := I) (M := M) g 2 X3) := h123sum
      _ ≤ 2 * (2 * (covariantJetNormSq (I := I) (M := M) g 2 X1 +
              covariantJetNormSq (I := I) (M := M) g 2 X2) +
            covariantJetNormSq (I := I) (M := M) g 2 X3) :=
        mul_le_mul_of_nonneg_left (add_le_add h12sum le_rfl) (by norm_num)
      _ = 4 * covariantJetNormSq (I := I) (M := M) g 2 X1 +
          4 * covariantJetNormSq (I := I) (M := M) g 2 X2 +
          2 * covariantJetNormSq (I := I) (M := M) g 2 X3 := by ring
  rw [deTurckLieBackgroundDifferenceLoweredCoefficient_sub (I := I) (M := M) g gT gU gB]
  change covariantJetNormSq (I := I) (M := M) g 2
    (((-1 : ℝ) • X1 + X2) + X3) ≤ _
  calc
    _ ≤ 4 * a ^ 2 + 4 * b ^ 2 + 2 * b ^ 2 := by
      exact hsum.trans
        (add_le_add
          (add_le_add
            (mul_le_mul_of_nonneg_left hX1 (show 0 ≤ (4 : ℝ) by norm_num))
            (mul_le_mul_of_nonneg_left hX2 (show 0 ≤ (4 : ℝ) by norm_num)))
          (mul_le_mul_of_nonneg_left hX3 (show 0 ≤ (2 : ℝ) by norm_num)))
    _ = 4 * a ^ 2 + 6 * b ^ 2 := by ring
    _ ≤ (2 * a + 3 * b) ^ 2 := four_six_sq_le_two_three_sq a b ha hb
    _ = (P * X + Q * Y) ^ 2 := by
      rw [two_three_mul_eq]

private theorem deTurckLieBackgroundDifferenceLoweredCoefficient_pairing_secondOrder_bound
    (hDim : Module.finrank ℝ E = 3)
    (g gB : SmoothRiemannianMetric I M) :
    ∃ B0 B1 : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B0 R) ∧
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B1 R) ∧
      ∀ (gT gU : SmoothRiemannianMetric I M)
        (T U : SmoothCcTensor g 0 2)
        (_hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        (_hU : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g U x u v =
            ccTensorBilin (I := I) g U x v u)
        (_hTtie : ∀ (x : M) (u v : TangentSpace I x),
          gT.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g T x u v)
        (_hUtie : ∀ (x : M) (u v : TangentSpace I x),
          gU.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g U x u v)
        {δ : ℝ} (_hδ_le : δ ≤ (1 : ℝ) / 3) (_hδ0 : 0 ≤ δ)
        (_hδT : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ)
        (_hδU : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g U) δ)
        (R A D2 D3 : ℝ),
        0 ≤ R → 0 ≤ A → 0 ≤ D2 → 0 ≤ D3 →
        covariantJetNormSq (I := I) (M := M) g 2 U ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 T ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 (T - U) ≤ D2 ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 (T - U) ≤ D3 ^ 2 →
      covariantJetNormSq (I := I) (M := M) g 2
          (deTurckLieBackgroundDifferenceLoweredCoefficient (I := I) (M := M) g gT gB -
            deTurckLieBackgroundDifferenceLoweredCoefficient (I := I) (M := M) g gU gB) ≤
        (B0 R * D3 + B1 R * D2 + B1 R * A * D2) ^ 2 := by
  obtain ⟨P, Q, hP, hQ, hraw⟩ :=
    deTurckLieBackgroundDifferenceLoweredCoefficient_raw_secondOrder_bound (I := I) (M := M) hDim g gB
  obtain ⟨W0, W1, hW0, hW1, hw⟩ :=
    exists_metricLoweredConnectionDifference_covariantJetNormSq_two_sub_tame_bound (I := I) (M := M) hDim g
      (δ₀ := (1 : ℝ) / 3) (by norm_num) (by norm_num)
  obtain ⟨S0, S1, hS0, hS1, hs⟩ :=
    exists_bilinearSlotInsertionCoefficient_connectionDifferenceEndomorphism_jet_two_difference_bound (I := I) (M := M) hDim g
  let fr : ℝ := Module.finrank ℝ E
  let B0 : ℝ → ℝ := fun R => P * W0 R + Q * (fr * S0 R)
  let B1 : ℝ → ℝ := fun R => P * W1 R + Q * (fr * S1 R)
  have hfr : 0 ≤ fr := Nat.cast_nonneg _
  refine ⟨B0, B1, ?_, ?_, ?_⟩
  · intro R hR
    exact add_nonneg (mul_nonneg hP (hW0 R hR))
      (mul_nonneg hQ (mul_nonneg hfr (hS0 R hR)))
  · intro R hR
    exact add_nonneg (mul_nonneg hP (hW1 R hR))
      (mul_nonneg hQ (mul_nonneg hfr (hS1 R hR)))
  · intro gT gU T U hT hU hTtie hUtie δ hδ_le hδ0 hδT hδU
      R A D2 D3 hR hA hD2 hD3 hU2 hT3 hTU2 hTU3
    let X : ℝ := W0 R * D3 + W1 R * D2 + W1 R * A * D2
    let Y : ℝ := fr * S0 R * D3 + fr * S1 R * D2 +
      fr * S1 R * A * D2
    have hX : 0 ≤ X :=
      add_nonneg
        (add_nonneg (mul_nonneg (hW0 R hR) hD3)
          (mul_nonneg (hW1 R hR) hD2))
        (mul_nonneg (mul_nonneg (hW1 R hR) hA) hD2)
    have hY : 0 ≤ Y :=
      add_nonneg
        (add_nonneg (mul_nonneg (mul_nonneg hfr (hS0 R hR)) hD3)
          (mul_nonneg (mul_nonneg hfr (hS1 R hR)) hD2))
        (mul_nonneg (mul_nonneg (mul_nonneg hfr (hS1 R hR)) hA) hD2)
    have hconnEq :
        metricLoweredConnectionDifference (I := I) (M := M) g gT g -
            metricLoweredConnectionDifference (I := I) (M := M) g gU g =
          metricLoweredConnectionDifferenceCoefficient (I := I) g gT -
            metricLoweredConnectionDifferenceCoefficient (I := I) g gU := by
      simp only [metricLoweredConnectionDifference_eq_sub]
      module
    have hconn : covariantJetNormSq (I := I) (M := M) g 2
        (metricLoweredConnectionDifferenceCoefficient (I := I) g gT -
          metricLoweredConnectionDifferenceCoefficient (I := I) g gU) ≤ X ^ 2 := by
      rw [← hconnEq]
      dsimp only [X]
      exact hw gT gU g T U hT hU hTtie hUtie
        hδ_le hδ0 hδT hδ_le hδ0 hδU
        R A D2 D3 hR hA hD2 hD3 hU2 hT3 hTU2 hTU3
    have harm : covariantJetNormSq (I := I) (M := M) g 2
        (deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g gT -
          deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g gU) ≤ Y ^ 2 := by
      rw [deTurckLieCovariantDerivativeSecondOrderCoefficient, deTurckLieCovariantDerivativeSecondOrderCoefficient]
      dsimp only [Y, fr]
      exact hs gT gU T U hT hU hTtie hUtie hδ_le hδ0 hδT hδU
        R A D2 D3 hR hA hD2 hD3 hU2 hT3 hTU2 hTU3
    calc
      _ ≤ (P * X + Q * Y) ^ 2 := hraw gT gU X Y hX hY hconn harm
      _ = (B0 R * D3 + B1 R * D2 + B1 R * A * D2) ^ 2 := by
        dsimp only [B0, B1, X, Y]
        ring

private theorem deTurckLieBackgroundDifferenceLoweredCoefficient_secondOrder_bound
    (hDim : Module.finrank ℝ E = 3)
    (g gB : SmoothRiemannianMetric I M) :
    ∃ C0 C1 : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ C0 R) ∧
      (∀ R : ℝ, 0 ≤ R → 0 ≤ C1 R) ∧
      ∀ (gT : SmoothRiemannianMetric I M)
        (T : SmoothCcTensor g 0 2)
        (_hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        (_hTtie : ∀ (x : M) (u v : TangentSpace I x),
          gT.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g T x u v)
        {δ : ℝ} (_hδ_le : δ ≤ (1 : ℝ) / 3) (_hδ0 : 0 ≤ δ)
        (_hδT : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ)
        (R A : ℝ), 0 ≤ R → 0 ≤ A →
        covariantJetNormSq (I := I) (M := M) g 2 T ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 T ≤ A ^ 2 →
      covariantJetNormSq (I := I) (M := M) g 2
          (deTurckLieBackgroundDifferenceLoweredCoefficient (I := I) (M := M) g gT gB) ≤
        (C0 R + C1 R * A) ^ 2 := by
  obtain ⟨B0, B1, hB0, hB1, hpair⟩ :=
    deTurckLieBackgroundDifferenceLoweredCoefficient_pairing_secondOrder_bound (I := I) (M := M) hDim g gB
  let J0 : ℝ := covariantJetNormSq (I := I) (M := M) g 2
    (deTurckLieBackgroundDifferenceLoweredCoefficient (I := I) (M := M) g g gB)
  let K : ℝ := Real.sqrt J0
  let C0 : ℝ → ℝ := fun R => 2 * (K + B1 0 * R)
  let C1 : ℝ → ℝ := fun R => 2 * (B0 0 + B1 0 * R)
  have hJ0 : 0 ≤ J0 := covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g _
  have hK : 0 ≤ K := Real.sqrt_nonneg _
  have hKsq : K ^ 2 = J0 := by
    simpa only [K] using Real.sq_sqrt hJ0
  refine ⟨C0, C1, ?_, ?_, ?_⟩
  · intro R hR
    exact mul_nonneg (by norm_num)
      (add_nonneg hK (mul_nonneg (hB1 0 (by norm_num)) hR))
  · intro R hR
    exact mul_nonneg (by norm_num)
      (add_nonneg (hB0 0 (by norm_num))
        (mul_nonneg (hB1 0 (by norm_num)) hR))
  · intro gT T hT hTtie δ hδ_le hδ0 hδT R A hR hA hT2 hT3
    have hzero : ∀ (x : M) (u v : TangentSpace I x),
        ccTensorBilin (I := I) g (0 : SmoothCcTensor g 0 2) x u v =
          ccTensorBilin (I := I) g (0 : SmoothCcTensor g 0 2) x v u := by
      intro x u v
      rw [ccTensorBilin_zero, ccTensorBilin_zero]
    have hzeroTie : ∀ (x : M) (u v : TangentSpace I x),
        g.inner x u v = g.inner x u v +
          ccTensorBilinSymm (I := I) g
            (0 : SmoothCcTensor g 0 2) x u v := by
      intro x u v
      rw [ccTensorBilinSymm_apply, ccTensorBilin_zero,
        ccTensorBilin_zero]
      ring
    have hzeroOp : gFibreOpBound (I := I) (M := M) g
        (ccTensorBilinSymm (I := I) g
          (0 : SmoothCcTensor g 0 2)) δ := by
      intro x v w
      rw [ccTensorBilinSymm_apply, ccTensorBilin_zero,
        ccTensorBilin_zero]
      simpa only [zero_add, mul_zero, abs_zero] using
        (mul_nonneg (mul_nonneg hδ0 (Real.sqrt_nonneg (g.inner x v v)))
          (Real.sqrt_nonneg (g.inner x w w)))
    have hz2 : covariantJetNormSq (I := I) (M := M) g 2
        (0 : SmoothCcTensor g 0 2) ≤ (0 : ℝ) ^ 2 := by
      rw [covariantJetNormSq_zero]
      norm_num
    have hTU2 : covariantJetNormSq (I := I) (M := M) g 2
        (T - (0 : SmoothCcTensor g 0 2)) ≤ R ^ 2 := by
      simpa only [sub_zero] using hT2
    have hTU3 : covariantJetNormSq (I := I) (M := M) g 3
        (T - (0 : SmoothCcTensor g 0 2)) ≤ A ^ 2 := by
      simpa only [sub_zero] using hT3
    have hpair0 : covariantJetNormSq (I := I) (M := M) g 2
        (deTurckLieBackgroundDifferenceLoweredCoefficient (I := I) (M := M) g gT gB -
          deTurckLieBackgroundDifferenceLoweredCoefficient (I := I) (M := M) g g gB) ≤
        (B0 0 * A + B1 0 * R + B1 0 * A * R) ^ 2 :=
      hpair gT g T (0 : SmoothCcTensor g 0 2)
        hT hzero hTtie hzeroTie hδ_le hδ0 hδT hzeroOp
        0 A R A (by norm_num) hA hR hA hz2 hT3 hTU2 hTU3
    have hdecomp : deTurckLieBackgroundDifferenceLoweredCoefficient (I := I) (M := M) g gT gB =
        (deTurckLieBackgroundDifferenceLoweredCoefficient (I := I) (M := M) g gT gB -
          deTurckLieBackgroundDifferenceLoweredCoefficient (I := I) (M := M) g g gB) +
        deTurckLieBackgroundDifferenceLoweredCoefficient (I := I) (M := M) g g gB := by
      module
    let L : ℝ := B0 0 * A + B1 0 * R + B1 0 * A * R
    have hL : 0 ≤ L := by
      dsimp only [L]
      exact add_nonneg
        (add_nonneg (mul_nonneg (hB0 0 (by norm_num)) hA)
          (mul_nonneg (hB1 0 (by norm_num)) hR))
        (mul_nonneg (mul_nonneg (hB1 0 (by norm_num)) hA) hR)
    have hmain : covariantJetNormSq (I := I) (M := M) g 2
        (deTurckLieBackgroundDifferenceLoweredCoefficient (I := I) (M := M) g gT gB) ≤
          2 * (L ^ 2 + J0) := by
      rw [hdecomp]
      exact (covariantJetNormSq_add_le (I := I) (M := M) g 2 _ _).trans
        (mul_le_mul_of_nonneg_left
          (add_le_add (by simpa only [L] using hpair0) le_rfl) (by norm_num))
    calc
      covariantJetNormSq (I := I) (M := M) g 2
          (deTurckLieBackgroundDifferenceLoweredCoefficient (I := I) (M := M) g gT gB) ≤
        2 * (L ^ 2 + J0) := hmain
      _ = 2 * (L ^ 2 + K ^ 2) := by rw [hKsq]
      _ ≤ (2 * (K + L)) ^ 2 := by
        nlinarith [mul_nonneg hK hL]
      _ = (C0 R + C1 R * A) ^ 2 := by
        dsimp only [C0, C1, L]
        ring

omit [NeZero (Module.finrank ℝ E)] in
private theorem reindexedThirdSlot_pairing_secondOrder_bound
    (g gT gU : SmoothRiemannianMetric I M)
    (T U : SmoothCcTensor g 0 2)
    (hTtie : ∀ (x : M) (u v : TangentSpace I x),
      gT.inner x u v =
        g.inner x u v + ccTensorBilinSymm (I := I) g T x u v)
    (hUtie : ∀ (x : M) (u v : TangentSpace I x),
      gU.inner x u v =
        g.inner x u v + ccTensorBilinSymm (I := I) g U x u v) :
    covariantJetNormSq (I := I) (M := M) g 2
        (slotInsertEndoCc (I := I) (M := M) g 3
            (metricComparisonEndomorphismField (I := I) (M := M) gT g) -
          slotInsertEndoCc (I := I) (M := M) g 3
            (metricComparisonEndomorphismField (I := I) (M := M) gU g)) ≤
      (Module.finrank ℝ E : ℝ) ^ 3 *
        covariantJetNormSq (I := I) (M := M) g 2 (T - U) := by
  rw [← slotInsertEndoCc_sub,
    DifferentialGeometry.Analysis.Sobolev.metricComparisonEndomorphismField_sub_reverse
      g gT gU T U hTtie hUtie]
  exact covariantJetNormSq_slotInsertEndoCc_symmRaiseEndo_le (I := I) (M := M) g 3 2 (T - U)

omit [NeZero (Module.finrank ℝ E)] in
private theorem reindexedThirdSlot_secondOrder_bound
    (g : SmoothRiemannianMetric I M) :
    ∃ B : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ B R) ∧
      ∀ (gm : SmoothRiemannianMetric I M)
        (P : SmoothCcTensor g 0 2)
        (_hP : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g P x u v =
            ccTensorBilin (I := I) g P x v u)
        (_htie : ∀ (x : M) (u v : TangentSpace I x),
          gm.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g P x u v)
        (R : ℝ),
        covariantJetNormSq (I := I) (M := M) g 2 P ≤ R ^ 2 →
      covariantJetNormSq (I := I) (M := M) g 2
          (slotInsertEndoCc (I := I) (M := M) g 3
            (metricComparisonEndomorphismField (I := I) (M := M) gm g)) ≤
        (B R) ^ 2 := by
  let A0 : SmoothCcTensor g 4 4 :=
    slotInsertEndoCc (I := I) (M := M) g 3
      (metricComparisonEndomorphismField (I := I) (M := M) g g)
  let J0 : ℝ := covariantJetNormSq (I := I) (M := M) g 2 A0
  let fr : ℝ := Module.finrank ℝ E
  let L : ℝ → ℝ := fun R => 2 * (fr ^ 3 * R ^ 2 + J0)
  let B : ℝ → ℝ := fun R => Real.sqrt (L R)
  have hJ0 : 0 ≤ J0 := covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g A0
  refine ⟨B, fun R => Real.sqrt_nonneg _, ?_⟩
  intro gm P hP htie R hP2
  have hzeroTie : ∀ (x : M) (u v : TangentSpace I x),
      g.inner x u v = g.inner x u v +
        ccTensorBilinSymm (I := I) g
          (0 : SmoothCcTensor g 0 2) x u v := by
    intro x u v
    rw [ccTensorBilinSymm_apply, ccTensorBilin_zero,
      ccTensorBilin_zero]
    ring
  let A : SmoothCcTensor g 4 4 :=
    slotInsertEndoCc (I := I) (M := M) g 3
      (metricComparisonEndomorphismField (I := I) (M := M) gm g)
  have hpair : covariantJetNormSq (I := I) (M := M) g 2 (A - A0) ≤
      fr ^ 3 * covariantJetNormSq (I := I) (M := M) g 2 P := by
    simpa only [A, A0, fr, sub_zero] using
      reindexedThirdSlot_pairing_secondOrder_bound (I := I) (M := M) g gm g P
        (0 : SmoothCcTensor g 0 2) htie hzeroTie
  have hpairR : covariantJetNormSq (I := I) (M := M) g 2 (A - A0) ≤
      fr ^ 3 * R ^ 2 :=
    hpair.trans (mul_le_mul_of_nonneg_left hP2 (by positivity))
  have hL : 0 ≤ L R := by
    dsimp only [L]
    exact mul_nonneg (by norm_num)
      (add_nonneg (mul_nonneg (by positivity) (sq_nonneg R)) hJ0)
  have hBsq : (B R) ^ 2 = L R := by
    simpa only [B] using Real.sq_sqrt hL
  have hAeq : A = (A - A0) + A0 := by module
  change covariantJetNormSq (I := I) (M := M) g 2 A ≤ (B R) ^ 2
  rw [hAeq]
  calc
    covariantJetNormSq (I := I) (M := M) g 2 ((A - A0) + A0) ≤
        2 * (covariantJetNormSq (I := I) (M := M) g 2 (A - A0) +
          covariantJetNormSq (I := I) (M := M) g 2 A0) :=
      covariantJetNormSq_add_le (I := I) (M := M) g 2 (A - A0) A0
    _ ≤ 2 * (fr ^ 3 * R ^ 2 + J0) :=
      mul_le_mul_of_nonneg_left
        (add_le_add hpairR le_rfl) (by norm_num)
    _ = L R := by rfl
    _ = (B R) ^ 2 := hBsq.symm

private theorem deTurckLieBackgroundDifferenceCoefficient_pairing_secondOrder_bound
    (hDim : Module.finrank ℝ E = 3)
    (g gB : SmoothRiemannianMetric I M) :
    ∃ B0 B1 : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B0 R) ∧
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B1 R) ∧
      ∀ (gT gU : SmoothRiemannianMetric I M)
        (T U : SmoothCcTensor g 0 2)
        (_hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        (_hU : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g U x u v =
            ccTensorBilin (I := I) g U x v u)
        (_hTtie : ∀ (x : M) (u v : TangentSpace I x),
          gT.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g T x u v)
        (_hUtie : ∀ (x : M) (u v : TangentSpace I x),
          gU.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g U x u v)
        {δ : ℝ} (_hδ_le : δ ≤ (1 : ℝ) / 3) (_hδ0 : 0 ≤ δ)
        (_hδT : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ)
        (_hδU : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g U) δ)
        (R A D2 D3 : ℝ),
        0 ≤ R → 0 ≤ A → 0 ≤ D2 → 0 ≤ D3 →
        covariantJetNormSq (I := I) (M := M) g 2 T ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 U ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 T ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 (T - U) ≤ D2 ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 (T - U) ≤ D3 ^ 2 →
      covariantJetNormSq (I := I) (M := M) g 2
          (deTurckLieBackgroundDifferenceCoefficient (I := I) (M := M) g gT gB -
            deTurckLieBackgroundDifferenceCoefficient (I := I) (M := M) g gU gB) ≤
        (B0 R * D3 + B1 R * D2 + B1 R * A * D2) ^ 2 := by
  obtain ⟨Br, hBr, hrev⟩ := reindexedThirdSlot_secondOrder_bound (I := I) (M := M) g
  obtain ⟨C, hC, _, happ⟩ :=
    exists_operatorFieldComposition_jet_estimates hDim g 0 4 4 (Or.inr rfl)
  obtain ⟨P0, P1, hP0, hP1, hlowPair⟩ :=
    deTurckLieBackgroundDifferenceLoweredCoefficient_pairing_secondOrder_bound (I := I) (M := M) hDim g gB
  obtain ⟨D0, D1, hD0, hD1, hlowBdd⟩ :=
    deTurckLieBackgroundDifferenceLoweredCoefficient_secondOrder_bound (I := I) (M := M) hDim g gB
  let fr : ℝ := Module.finrank ℝ E
  let sf : ℝ := Real.sqrt (fr ^ 3)
  let B0 : ℝ → ℝ := fun R => 2 * C * (Br R * P0 R)
  let B1 : ℝ → ℝ := fun R =>
    2 * C * (sf * (D0 R + D1 R) + Br R * P1 R)
  have hfr : 0 ≤ fr := Nat.cast_nonneg _
  have hsf : 0 ≤ sf := Real.sqrt_nonneg _
  have hsfSq : sf ^ 2 = fr ^ 3 := by
    simpa only [sf] using Real.sq_sqrt (pow_nonneg hfr 3)
  refine ⟨B0, B1, ?_, ?_, ?_⟩
  · intro R hR
    exact mul_nonneg (mul_nonneg (by norm_num) hC)
      (mul_nonneg (hBr R) (hP0 R hR))
  · intro R hR
    exact mul_nonneg (mul_nonneg (by norm_num) hC)
      (add_nonneg
        (mul_nonneg hsf (add_nonneg (hD0 R hR) (hD1 R hR)))
        (mul_nonneg (hBr R) (hP1 R hR)))
  · intro gT gU T U hT hU hTtie hUtie δ hδ_le hδ0 hδT hδU
      R A D2 D3 hR hA hD2 hD3 hT2 hU2 hT3 hTU2 hTU3
    let ST : SmoothCcTensor g 4 4 :=
      slotInsertEndoCc (I := I) (M := M) g 3
        (metricComparisonEndomorphismField (I := I) (M := M) gT g)
    let SU : SmoothCcTensor g 4 4 :=
      slotInsertEndoCc (I := I) (M := M) g 3
        (metricComparisonEndomorphismField (I := I) (M := M) gU g)
    let LT : SmoothCcTensor g 0 4 :=
      deTurckLieBackgroundDifferenceLoweredCoefficient (I := I) (M := M) g gT gB
    let LU : SmoothCcTensor g 0 4 :=
      deTurckLieBackgroundDifferenceLoweredCoefficient (I := I) (M := M) g gU gB
    let HT : SmoothCcTensor g 0 4 :=
      ccOperatorFieldComp (I := I) (M := M) g 0 4 4 ST LT
    let HU : SmoothCcTensor g 0 4 :=
      ccOperatorFieldComp (I := I) (M := M) g 0 4 4 SU LU
    let FD : ℝ := sf * D2
    let FB : ℝ := Br R
    let WB : ℝ := D0 R + D1 R * A
    let WD : ℝ := P0 R * D3 + P1 R * D2 + P1 R * A * D2
    have hFD : 0 ≤ FD := mul_nonneg hsf hD2
    have hFB : 0 ≤ FB := hBr R
    have hWB : 0 ≤ WB :=
      add_nonneg (hD0 R hR) (mul_nonneg (hD1 R hR) hA)
    have hWD : 0 ≤ WD :=
      add_nonneg
        (add_nonneg (mul_nonneg (hP0 R hR) hD3)
          (mul_nonneg (hP1 R hR) hD2))
        (mul_nonneg (mul_nonneg (hP1 R hR) hA) hD2)
    have hSD : covariantJetNormSq (I := I) (M := M) g 2 (ST - SU) ≤ FD ^ 2 := by
      refine (reindexedThirdSlot_pairing_secondOrder_bound (I := I) (M := M) g gT gU T U
        hTtie hUtie).trans ?_
      calc
        fr ^ 3 * covariantJetNormSq (I := I) (M := M) g 2 (T - U) ≤
            fr ^ 3 * D2 ^ 2 :=
          mul_le_mul_of_nonneg_left hTU2 (pow_nonneg hfr 3)
        _ = FD ^ 2 := by
          simp only [FD, mul_pow, hsfSq]
    have hSU : covariantJetNormSq (I := I) (M := M) g 2 SU ≤ FB ^ 2 := by
      simpa only [SU, FB] using hrev gU U hU hUtie R hU2
    have hLT : covariantJetNormSq (I := I) (M := M) g 2 LT ≤ WB ^ 2 := by
      simpa only [LT, WB] using
        hlowBdd gT T hT hTtie hδ_le hδ0 hδT R A hR hA hT2 hT3
    have hLD : covariantJetNormSq (I := I) (M := M) g 2 (LT - LU) ≤ WD ^ 2 := by
      simpa only [LT, LU, WD] using
        hlowPair gT gU T U hT hU hTtie hUtie hδ_le hδ0 hδT hδU
          R A D2 D3 hR hA hD2 hD3 hU2 hT3 hTU2 hTU3
    have hhalf : covariantJetNormSq (I := I) (M := M) g 2 (HT - HU) ≤
        (C * (FD * WB + FB * WD)) ^ 2 := by
      simpa only [HT, HU] using
        happ ST SU LT LU FD FB WB WD hFD hFB hWB hWD hSD hSU hLT hLD
    have hcore : deTurckLieBackgroundDifferenceCoefficient (I := I) (M := M) g gT gB -
        deTurckLieBackgroundDifferenceCoefficient (I := I) (M := M) g gU gB =
        domDomCongrSection (I := I) g (Equiv.swap (0 : Fin 4) 1) (HT - HU) +
          (HT - HU) := by
      rw [deTurckLieBackgroundDifferenceCoefficient, deTurckLieBackgroundDifferenceCoefficient]
      change (domDomCongrSection (I := I) g (Equiv.swap (0 : Fin 4) 1) HT + HT) -
        (domDomCongrSection (I := I) g (Equiv.swap (0 : Fin 4) 1) HU + HU) = _
      rw [domDomCongrSection_sub]
      module
    have hcoreJet : covariantJetNormSq (I := I) (M := M) g 2
        (deTurckLieBackgroundDifferenceCoefficient (I := I) (M := M) g gT gB -
          deTurckLieBackgroundDifferenceCoefficient (I := I) (M := M) g gU gB) ≤
        4 * covariantJetNormSq (I := I) (M := M) g 2 (HT - HU) := by
      rw [hcore]
      calc
        covariantJetNormSq (I := I) (M := M) g 2
            (domDomCongrSection (I := I) g (Equiv.swap (0 : Fin 4) 1) (HT - HU) +
              (HT - HU)) ≤
          2 * (covariantJetNormSq (I := I) (M := M) g 2
              (domDomCongrSection (I := I) g (Equiv.swap (0 : Fin 4) 1) (HT - HU)) +
            covariantJetNormSq (I := I) (M := M) g 2 (HT - HU)) :=
          covariantJetNormSq_add_le (I := I) (M := M) g 2 _ _
        _ = 4 * covariantJetNormSq (I := I) (M := M) g 2 (HT - HU) := by
          rw [covariantJetNormSq_domDomCongrSection]
          ring
    let Z : ℝ := 2 * C * (FD * WB + FB * WD)
    let Qout : ℝ := B0 R * D3 + B1 R * D2 + B1 R * A * D2
    have hZ : 0 ≤ Z :=
      mul_nonneg (mul_nonneg (by norm_num) hC)
        (add_nonneg (mul_nonneg hFD hWB) (mul_nonneg hFB hWD))
    have hmain : covariantJetNormSq (I := I) (M := M) g 2
        (deTurckLieBackgroundDifferenceCoefficient (I := I) (M := M) g gT gB -
          deTurckLieBackgroundDifferenceCoefficient (I := I) (M := M) g gU gB) ≤ Z ^ 2 :=
      hcoreJet.trans <| calc
        4 * covariantJetNormSq (I := I) (M := M) g 2 (HT - HU) ≤
            4 * (C * (FD * WB + FB * WD)) ^ 2 :=
          mul_le_mul_of_nonneg_left hhalf (by norm_num)
        _ = Z ^ 2 := by
          dsimp only [Z]
          ring
    have he0 : 0 ≤ 2 * C * sf * D1 R * D2 :=
      mul_nonneg
        (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC) hsf)
          (hD1 R hR)) hD2
    have he1 : 0 ≤ 2 * C * sf * D0 R * A * D2 :=
      mul_nonneg
        (mul_nonneg
          (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC) hsf)
            (hD0 R hR)) hA) hD2
    have hQeq : Qout = Z +
        (2 * C * sf * D1 R * D2 + 2 * C * sf * D0 R * A * D2) := by
      dsimp only [Qout, Z, B0, B1, FD, FB, WB, WD]
      ring
    have hZQ : Z ≤ Qout := by
      rw [hQeq]
      exact le_add_of_nonneg_right (add_nonneg he0 he1)
    calc
      covariantJetNormSq (I := I) (M := M) g 2
          (deTurckLieBackgroundDifferenceCoefficient (I := I) (M := M) g gT gB -
            deTurckLieBackgroundDifferenceCoefficient (I := I) (M := M) g gU gB) ≤ Z ^ 2 := hmain
      _ ≤ Qout ^ 2 := pow_le_pow_left₀ hZ hZQ 2
      _ = (B0 R * D3 + B1 R * D2 + B1 R * A * D2) ^ 2 := by
        rfl

private theorem deTurckLieBackgroundDifferenceCoefficient_secondOrder_bound
    (hDim : Module.finrank ℝ E = 3)
    (g gB : SmoothRiemannianMetric I M) :
    ∃ C0 C1 : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ C0 R) ∧
      (∀ R : ℝ, 0 ≤ R → 0 ≤ C1 R) ∧
      ∀ (gT : SmoothRiemannianMetric I M)
        (T : SmoothCcTensor g 0 2)
        (_hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        (_hTtie : ∀ (x : M) (u v : TangentSpace I x),
          gT.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g T x u v)
        {δ : ℝ} (_hδ_le : δ ≤ (1 : ℝ) / 3) (_hδ0 : 0 ≤ δ)
        (_hδT : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ)
        (R A : ℝ), 0 ≤ R → 0 ≤ A →
        covariantJetNormSq (I := I) (M := M) g 2 T ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 T ≤ A ^ 2 →
      covariantJetNormSq (I := I) (M := M) g 2
          (deTurckLieBackgroundDifferenceCoefficient (I := I) (M := M) g gT gB) ≤
        (C0 R + C1 R * A) ^ 2 := by
  obtain ⟨B0, B1, hB0, hB1, hpair⟩ :=
    deTurckLieBackgroundDifferenceCoefficient_pairing_secondOrder_bound (I := I) (M := M) hDim g gB
  let J0 : ℝ := covariantJetNormSq (I := I) (M := M) g 2
    (deTurckLieBackgroundDifferenceCoefficient (I := I) (M := M) g g gB)
  let K : ℝ := Real.sqrt J0
  let C0 : ℝ → ℝ := fun R => 2 * (K + B1 R * R)
  let C1 : ℝ → ℝ := fun R => 2 * (B0 R + B1 R * R)
  have hJ0 : 0 ≤ J0 := covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g _
  have hK : 0 ≤ K := Real.sqrt_nonneg _
  have hKsq : K ^ 2 = J0 := by
    simpa only [K] using Real.sq_sqrt hJ0
  refine ⟨C0, C1, ?_, ?_, ?_⟩
  · intro R hR
    exact mul_nonneg (by norm_num)
      (add_nonneg hK (mul_nonneg (hB1 R hR) hR))
  · intro R hR
    exact mul_nonneg (by norm_num)
      (add_nonneg (hB0 R hR) (mul_nonneg (hB1 R hR) hR))
  · intro gT T hT hTtie δ hδ_le hδ0 hδT R A hR hA hT2 hT3
    have hzero : ∀ (x : M) (u v : TangentSpace I x),
        ccTensorBilin (I := I) g (0 : SmoothCcTensor g 0 2) x u v =
          ccTensorBilin (I := I) g (0 : SmoothCcTensor g 0 2) x v u := by
      intro x u v
      rw [ccTensorBilin_zero, ccTensorBilin_zero]
    have hzeroTie : ∀ (x : M) (u v : TangentSpace I x),
        g.inner x u v = g.inner x u v +
          ccTensorBilinSymm (I := I) g
            (0 : SmoothCcTensor g 0 2) x u v := by
      intro x u v
      rw [ccTensorBilinSymm_apply, ccTensorBilin_zero,
        ccTensorBilin_zero]
      ring
    have hzeroOp : gFibreOpBound (I := I) (M := M) g
        (ccTensorBilinSymm (I := I) g
          (0 : SmoothCcTensor g 0 2)) δ := by
      intro x v w
      rw [ccTensorBilinSymm_apply, ccTensorBilin_zero,
        ccTensorBilin_zero]
      simpa only [zero_add, mul_zero, abs_zero] using
        (mul_nonneg (mul_nonneg hδ0 (Real.sqrt_nonneg (g.inner x v v)))
          (Real.sqrt_nonneg (g.inner x w w)))
    have hz2 : covariantJetNormSq (I := I) (M := M) g 2
        (0 : SmoothCcTensor g 0 2) ≤ R ^ 2 := by
      rw [covariantJetNormSq_zero]
      exact sq_nonneg R
    have hTU2 : covariantJetNormSq (I := I) (M := M) g 2
        (T - (0 : SmoothCcTensor g 0 2)) ≤ R ^ 2 := by
      simpa only [sub_zero] using hT2
    have hTU3 : covariantJetNormSq (I := I) (M := M) g 3
        (T - (0 : SmoothCcTensor g 0 2)) ≤ A ^ 2 := by
      simpa only [sub_zero] using hT3
    have hpair0 : covariantJetNormSq (I := I) (M := M) g 2
        (deTurckLieBackgroundDifferenceCoefficient (I := I) (M := M) g gT gB -
          deTurckLieBackgroundDifferenceCoefficient (I := I) (M := M) g g gB) ≤
        (B0 R * A + B1 R * R + B1 R * A * R) ^ 2 :=
      hpair gT g T (0 : SmoothCcTensor g 0 2)
        hT hzero hTtie hzeroTie hδ_le hδ0 hδT hzeroOp
        R A R A hR hA hR hA hT2 hz2 hT3 hTU2 hTU3
    have hdecomp : deTurckLieBackgroundDifferenceCoefficient (I := I) (M := M) g gT gB =
        (deTurckLieBackgroundDifferenceCoefficient (I := I) (M := M) g gT gB -
          deTurckLieBackgroundDifferenceCoefficient (I := I) (M := M) g g gB) +
        deTurckLieBackgroundDifferenceCoefficient (I := I) (M := M) g g gB := by
      module
    let L : ℝ := B0 R * A + B1 R * R + B1 R * A * R
    have hL : 0 ≤ L := by
      dsimp only [L]
      exact add_nonneg
        (add_nonneg (mul_nonneg (hB0 R hR) hA)
          (mul_nonneg (hB1 R hR) hR))
        (mul_nonneg (mul_nonneg (hB1 R hR) hA) hR)
    have hmain : covariantJetNormSq (I := I) (M := M) g 2
        (deTurckLieBackgroundDifferenceCoefficient (I := I) (M := M) g gT gB) ≤
          2 * (L ^ 2 + J0) := by
      rw [hdecomp]
      exact (covariantJetNormSq_add_le (I := I) (M := M) g 2 _ _).trans
        (mul_le_mul_of_nonneg_left
          (add_le_add (by simpa only [L] using hpair0) le_rfl) (by norm_num))
    calc
      covariantJetNormSq (I := I) (M := M) g 2
          (deTurckLieBackgroundDifferenceCoefficient (I := I) (M := M) g gT gB) ≤
        2 * (L ^ 2 + J0) := hmain
      _ = 2 * (L ^ 2 + K ^ 2) := by rw [hKsq]
      _ ≤ (2 * (K + L)) ^ 2 := by
        nlinarith [mul_nonneg hK hL]
      _ = (C0 R + C1 R * A) ^ 2 := by
        dsimp only [C0, C1, L]
        ring

private noncomputable def deTurckLieConnectionDifferenceDerivativeBackgroundTransfer
    (g : SmoothRiemannianMetric I M) (S : SmoothCcTensor g 0 4) :
    SmoothCcTensor g 2 6 :=
  rsDomDomCongrSection (I := I) (M := M) g 2 6 pairTracePermutation
    (slotExtendIter (I := I) (M := M) g 0 4 2 S)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
private theorem deTurckLieConnectionDifferenceDerivativeBackgroundTransfer_sub
    (g : SmoothRiemannianMetric I M) (A B : SmoothCcTensor g 0 4) :
    deTurckLieConnectionDifferenceDerivativeBackgroundTransfer (I := I) (M := M) g (A - B) =
      deTurckLieConnectionDifferenceDerivativeBackgroundTransfer (I := I) (M := M) g A -
        deTurckLieConnectionDifferenceDerivativeBackgroundTransfer (I := I) (M := M) g B := by
  unfold deTurckLieConnectionDifferenceDerivativeBackgroundTransfer
  rw [DifferentialGeometry.Analysis.Spectral.slotExtendIter_sub, rsDomDomCongr_sub]

omit [NeZero (Module.finrank ℝ E)] in
private theorem covariantJetNormSq_two_deTurckLieConnectionDifferenceDerivativeBackgroundTransfer_le
    (g : SmoothRiemannianMetric I M) (S : SmoothCcTensor g 0 4) :
    covariantJetNormSq (I := I) (M := M) g 2
        (deTurckLieConnectionDifferenceDerivativeBackgroundTransfer (I := I) (M := M) g S) ≤
      (Module.finrank ℝ E : ℝ) ^ 2 *
        covariantJetNormSq (I := I) (M := M) g 2 S := by
  unfold deTurckLieConnectionDifferenceDerivativeBackgroundTransfer
  rw [covariantJetNormSq_rsDomDomCongrSection]
  exact covariantJetNormSq_slotExtendIter_le g 0 4 2 S

theorem exists_deTurckLieConnectionDifferenceDerivCoeffField_background_difference_jet_two_difference_bound
    (hDim : Module.finrank ℝ E = 3)
    (g gB : SmoothRiemannianMetric I M) :
    ∃ ρ : ℝ, ∃ B0 B1 : ℝ → ℝ,
      0 < ρ ∧
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B0 R) ∧
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B1 R) ∧
      ∀ (gT gU : SmoothRiemannianMetric I M)
        (T U : SmoothCcTensor g 0 2)
        (_hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        (_hU : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g U x u v =
            ccTensorBilin (I := I) g U x v u)
        (_hTtie : ∀ (x : M) (u v : TangentSpace I x),
          gT.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g T x u v)
        (_hUtie : ∀ (x : M) (u v : TangentSpace I x),
          gU.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g U x u v)
        {δ : ℝ} (_hδ_le : δ ≤ (1 : ℝ) / 3) (_hδ0 : 0 ≤ δ)
        (_hδT : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ)
        (_hδU : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g U) δ),
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ ρ →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ ≤ ρ →
        ∀ (R A D2 D3 : ℝ),
        0 ≤ R → 0 ≤ A → 0 ≤ D2 → 0 ≤ D3 →
        covariantJetNormSq (I := I) (M := M) g 2 T ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 U ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 T ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 (T - U) ≤ D2 ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 (T - U) ≤ D3 ^ 2 →
      let N := ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (T - U)‖
      covariantJetNormSq (I := I) (M := M) g 2
          ((deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g gT gB -
              deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g gT g) -
            (deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g gU gB -
              deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g gU g)) ≤
        (B0 R * D3 + B1 R * D2 + B1 R * A * D2 +
          B1 R * N + B1 R * A * N) ^ 2 := by
  obtain ⟨C, hC, _, happ⟩ :=
    exists_operatorFieldComposition_jet_estimates hDim g 2 6 2 (Or.inr rfl)
  obtain ⟨Bc0, Bc1, hBc0, hBc1, hcore⟩ :=
    deTurckLieBackgroundDifferenceCoefficient_pairing_secondOrder_bound (I := I) (M := M) hDim g gB
  obtain ⟨Bt0, Bt1, hBt0, hBt1, hcoreBdd⟩ :=
    deTurckLieBackgroundDifferenceCoefficient_secondOrder_bound (I := I) (M := M) hDim g gB
  obtain ⟨ρ, Cp, Pb, hρ, hCp, hPb, htracePair, htraceBdd⟩ :=
    pairTrace_h2_bounds hDim g
  let fr : ℝ := Module.finrank ℝ E
  let a : ℝ := C * fr
  let S : ℝ → ℝ := fun R =>
    Pb * Bc1 R + Cp * Bt0 R + Cp * Bt1 R
  let B0 : ℝ → ℝ := fun R => a * (Pb * Bc0 R)
  let B1 : ℝ → ℝ := fun R => a * S R
  have hfr : 0 ≤ fr := Nat.cast_nonneg _
  have ha : 0 ≤ a := mul_nonneg hC hfr
  refine ⟨ρ, B0, B1, hρ, ?_, ?_, ?_⟩
  · intro R hR
    exact mul_nonneg ha (mul_nonneg hPb (hBc0 R hR))
  · intro R hR
    exact mul_nonneg ha
      (add_nonneg
        (add_nonneg (mul_nonneg hPb (hBc1 R hR))
          (mul_nonneg hCp (hBt0 R hR)))
        (mul_nonneg hCp (hBt1 R hR)))
  · intro gT gU T U hT hU hTtie hUtie δ hδ_le hδ0 hδT hδU
      hTHs hUHs R A D2 D3 hR hA hD2 hD3 hT2 hU2 hT3 hTU2 hTU3
    dsimp only
    let N : ℝ :=
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (T - U)‖
    let PT : SmoothCcTensor g 6 2 :=
      cometricDoublePairTraceCoefficient g gT
    let PU : SmoothCcTensor g 6 2 :=
      cometricDoublePairTraceCoefficient g gU
    let XT : SmoothCcTensor g 2 6 :=
      deTurckLieConnectionDifferenceDerivativeBackgroundTransfer (I := I) (M := M) g
        (deTurckLieBackgroundDifferenceCoefficient (I := I) (M := M) g gT gB)
    let XU : SmoothCcTensor g 2 6 :=
      deTurckLieConnectionDifferenceDerivativeBackgroundTransfer (I := I) (M := M) g
        (deTurckLieBackgroundDifferenceCoefficient (I := I) (M := M) g gU gB)
    let YT : SmoothCcTensor g 2 2 :=
      ccOperatorFieldComp (I := I) (M := M) g 2 6 2 PT XT
    let YU : SmoothCcTensor g 2 2 :=
      ccOperatorFieldComp (I := I) (M := M) g 2 6 2 PU XU
    let FT : SmoothCcTensor g 2 2 :=
      deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g gT gB -
        deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g gT g
    let FU : SmoothCcTensor g 2 2 :=
      deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g gU gB -
        deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g gU g
    let X : ℝ := Bc0 R * D3 + Bc1 R * D2 + Bc1 R * A * D2
    let Y : ℝ := Bt0 R + Bt1 R * A
    have hN : 0 ≤ N := norm_nonneg _
    have hX : 0 ≤ X :=
      add_nonneg
        (add_nonneg (mul_nonneg (hBc0 R hR) hD3)
          (mul_nonneg (hBc1 R hR) hD2))
        (mul_nonneg (mul_nonneg (hBc1 R hR) hA) hD2)
    have hY : 0 ≤ Y :=
      add_nonneg (hBt0 R hR) (mul_nonneg (hBt1 R hR) hA)
    have hFT : FT = (-1 : ℝ) • YT := by
      dsimp only [FT, YT, PT, XT]
      simpa only [deTurckLieConnectionDifferenceDerivativeBackgroundTransfer] using
        (deTurckLieConnectionDifferenceDerivative_backgroundDifference_eq (I := I) (M := M) g gB gT)
    have hFU : FU = (-1 : ℝ) • YU := by
      dsimp only [FU, YU, PU, XU]
      simpa only [deTurckLieConnectionDifferenceDerivativeBackgroundTransfer] using
        (deTurckLieConnectionDifferenceDerivative_backgroundDifference_eq (I := I) (M := M) g gB gU)
    have hFsub : FT - FU = (-1 : ℝ) • (YT - YU) := by
      rw [hFT, hFU]
      module
    have hXsub : XT - XU =
        deTurckLieConnectionDifferenceDerivativeBackgroundTransfer (I := I) (M := M) g
          (deTurckLieBackgroundDifferenceCoefficient (I := I) (M := M) g gT gB -
            deTurckLieBackgroundDifferenceCoefficient (I := I) (M := M) g gU gB) := by
      simpa only [XT, XU] using
        (deTurckLieConnectionDifferenceDerivativeBackgroundTransfer_sub (I := I) (M := M) g
          (deTurckLieBackgroundDifferenceCoefficient (I := I) (M := M) g gT gB)
          (deTurckLieBackgroundDifferenceCoefficient (I := I) (M := M) g gU gB)).symm
    have hTHsp : ‖ccTensorToHs (I := I) (M := M) g 2
        (2 : ℝ) T‖ ≤ ρ := hTHs
    have hUHsp : ‖ccTensorToHs (I := I) (M := M) g 2
        (2 : ℝ) U‖ ≤ ρ := hUHs
    have hUHsb : ‖ccTensorToHs (I := I) (M := M) g 2
        (2 : ℝ) U‖ ≤ ρ := hUHs
    have hPU : covariantJetNormSq (I := I) (M := M) g 2 PU ≤ Pb ^ 2 := by
      simpa only [PU] using htraceBdd U gU hUtie hUHsb
    have hPD : covariantJetNormSq (I := I) (M := M) g 2 (PT - PU) ≤
        (Cp * N) ^ 2 := by
      simpa only [PT, PU, N] using
        htracePair T U gT gU hTtie hUtie hTHsp hUHsp
    have hcoreD : covariantJetNormSq (I := I) (M := M) g 2
        (deTurckLieBackgroundDifferenceCoefficient (I := I) (M := M) g gT gB -
          deTurckLieBackgroundDifferenceCoefficient (I := I) (M := M) g gU gB) ≤ X ^ 2 := by
      simpa only [X] using
        hcore gT gU T U hT hU hTtie hUtie hδ_le hδ0 hδT hδU
          R A D2 D3 hR hA hD2 hD3 hT2 hU2 hT3 hTU2 hTU3
    have hcoreT : covariantJetNormSq (I := I) (M := M) g 2
        (deTurckLieBackgroundDifferenceCoefficient (I := I) (M := M) g gT gB) ≤ Y ^ 2 := by
      simpa only [Y] using
        hcoreBdd gT T hT hTtie hδ_le hδ0 hδT R A hR hA hT2 hT3
    have hXD : covariantJetNormSq (I := I) (M := M) g 2 (XT - XU) ≤
        (fr * X) ^ 2 := by
      rw [hXsub]
      calc
        covariantJetNormSq (I := I) (M := M) g 2
            (deTurckLieConnectionDifferenceDerivativeBackgroundTransfer (I := I) (M := M) g
              (deTurckLieBackgroundDifferenceCoefficient (I := I) (M := M) g gT gB -
                deTurckLieBackgroundDifferenceCoefficient (I := I) (M := M) g gU gB)) ≤
          fr ^ 2 * covariantJetNormSq (I := I) (M := M) g 2
            (deTurckLieBackgroundDifferenceCoefficient (I := I) (M := M) g gT gB -
              deTurckLieBackgroundDifferenceCoefficient (I := I) (M := M) g gU gB) :=
          covariantJetNormSq_two_deTurckLieConnectionDifferenceDerivativeBackgroundTransfer_le (I := I) (M := M) g _
        _ ≤ fr ^ 2 * X ^ 2 :=
          mul_le_mul_of_nonneg_left hcoreD (pow_nonneg hfr 2)
        _ = (fr * X) ^ 2 := by ring
    have hXT : covariantJetNormSq (I := I) (M := M) g 2 XT ≤
        (fr * Y) ^ 2 := by
      dsimp only [XT]
      calc
        covariantJetNormSq (I := I) (M := M) g 2
            (deTurckLieConnectionDifferenceDerivativeBackgroundTransfer (I := I) (M := M) g
              (deTurckLieBackgroundDifferenceCoefficient (I := I) (M := M) g gT gB)) ≤
          fr ^ 2 * covariantJetNormSq (I := I) (M := M) g 2
            (deTurckLieBackgroundDifferenceCoefficient (I := I) (M := M) g gT gB) :=
          covariantJetNormSq_two_deTurckLieConnectionDifferenceDerivativeBackgroundTransfer_le (I := I) (M := M) g _
        _ ≤ fr ^ 2 * Y ^ 2 :=
          mul_le_mul_of_nonneg_left hcoreT (pow_nonneg hfr 2)
        _ = (fr * Y) ^ 2 := by ring
    have hpairY : covariantJetNormSq (I := I) (M := M) g 2 (YT - YU) ≤
        (C * ((Cp * N) * (fr * Y) + Pb * (fr * X))) ^ 2 := by
      simpa only [YT, YU] using
        happ PT PU XT XU (Cp * N) Pb (fr * Y) (fr * X)
          (mul_nonneg hCp hN) hPb (mul_nonneg hfr hY)
          (mul_nonneg hfr hX) hPD hPU hXT hXD
    have hFjet : covariantJetNormSq (I := I) (M := M) g 2 (FT - FU) =
        covariantJetNormSq (I := I) (M := M) g 2 (YT - YU) := by
      rw [hFsub]
      simpa only [neg_one_sq, one_mul] using
        (covariantJetNormSq_smul (I := I) (M := M) g 2 (-1 : ℝ) (YT - YU))
    let V : ℝ :=
      Pb * Bc0 R * D3 + Pb * Bc1 R * D2 + Pb * Bc1 R * A * D2 +
        Cp * Bt0 R * N + Cp * Bt1 R * A * N
    let W : ℝ :=
      Pb * Bc0 R * D3 + S R * D2 + S R * A * D2 + S R * N + S R * A * N
    have hPbBc : Pb * Bc1 R ≤ S R := by
      dsimp only [S]
      exact (le_add_of_nonneg_right (mul_nonneg hCp (hBt0 R hR))).trans
        (le_add_of_nonneg_right (mul_nonneg hCp (hBt1 R hR)))
    have hCpBt0 : Cp * Bt0 R ≤ S R := by
      dsimp only [S]
      exact (le_add_of_nonneg_left (mul_nonneg hPb (hBc1 R hR))).trans
        (le_add_of_nonneg_right (mul_nonneg hCp (hBt1 R hR)))
    have hCpBt1 : Cp * Bt1 R ≤ S R := by
      dsimp only [S]
      exact le_add_of_nonneg_left
        (add_nonneg (mul_nonneg hPb (hBc1 R hR))
          (mul_nonneg hCp (hBt0 R hR)))
    have hVleW : V ≤ W := by
      dsimp only [V, W]
      exact add_le_add
        (add_le_add
          (add_le_add
            (add_le_add le_rfl
              (mul_le_mul_of_nonneg_right hPbBc hD2))
            (by
              simpa only [mul_assoc] using
                mul_le_mul_of_nonneg_right hPbBc (mul_nonneg hA hD2)))
          (mul_le_mul_of_nonneg_right hCpBt0 hN))
        (by
          simpa only [mul_assoc] using
            mul_le_mul_of_nonneg_right hCpBt1 (mul_nonneg hA hN))
    have hrootEq :
        C * ((Cp * N) * (fr * Y) + Pb * (fr * X)) = a * V := by
      dsimp only [a, V, X, Y]
      ring
    have htargetEq :
        B0 R * D3 + B1 R * D2 + B1 R * A * D2 +
            B1 R * N + B1 R * A * N = a * W := by
      dsimp only [B0, B1, W]
      ring
    have hroot0 : 0 ≤ C * ((Cp * N) * (fr * Y) + Pb * (fr * X)) :=
      mul_nonneg hC
        (add_nonneg
          (mul_nonneg (mul_nonneg hCp hN) (mul_nonneg hfr hY))
          (mul_nonneg hPb (mul_nonneg hfr hX)))
    have hrootLe : C * ((Cp * N) * (fr * Y) + Pb * (fr * X)) ≤
        B0 R * D3 + B1 R * D2 + B1 R * A * D2 +
          B1 R * N + B1 R * A * N := by
      rw [hrootEq, htargetEq]
      exact mul_le_mul_of_nonneg_left hVleW ha
    change covariantJetNormSq (I := I) (M := M) g 2 (FT - FU) ≤
      (B0 R * D3 + B1 R * D2 + B1 R * A * D2 +
        B1 R * N + B1 R * A * N) ^ 2
    rw [hFjet]
    exact hpairY.trans (pow_le_pow_left₀ hroot0 hrootLe 2)

omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem deTurckLieCoefficient_backgroundDifference_split
    (g gT gU gB : SmoothRiemannianMetric I M) :
    ((deTurckLieCoeffField (I := I) (M := M) g gT gB +
          lieCorrectionZeroField (I := I) (M := M) g gT gB) -
        (deTurckLieCoeffField (I := I) (M := M) g gT g +
          lieCorrectionZeroField (I := I) (M := M) g gT g)) -
      ((deTurckLieCoeffField (I := I) (M := M) g gU gB +
          lieCorrectionZeroField (I := I) (M := M) g gU gB) -
        (deTurckLieCoeffField (I := I) (M := M) g gU g +
          lieCorrectionZeroField (I := I) (M := M) g gU g)) =
      (((deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g gT gB -
            deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g gT g) -
          (deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g gU gB -
            deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g gU g)) +
        (((deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g gT gB -
              deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g gT g) +
            (lieCorrectionZeroInsertion (I := I) (M := M) g gT gB -
              lieCorrectionZeroInsertion (I := I) (M := M) g gT g)) -
          ((deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g gU gB -
              deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g gU g) +
            (lieCorrectionZeroInsertion (I := I) (M := M) g gU gB -
              lieCorrectionZeroInsertion (I := I) (M := M) g gU g)))) +
      ((lieCorrectionZeroMixedConnection (I := I) (M := M) g gT gB -
          lieCorrectionZeroMixedConnection (I := I) (M := M) g gT g) -
        (lieCorrectionZeroMixedConnection (I := I) (M := M) g gU gB -
          lieCorrectionZeroMixedConnection (I := I) (M := M) g gU g)) := by
  rw [← deTurckLieConnectionDifferenceDerivCoeffField_add_deTurckLieCovariantDerivativeInsertionField
      (I := I) (M := M) g gT gB,
    ← deTurckLieConnectionDifferenceDerivCoeffField_add_deTurckLieCovariantDerivativeInsertionField
      (I := I) (M := M) g gT g,
    ← deTurckLieConnectionDifferenceDerivCoeffField_add_deTurckLieCovariantDerivativeInsertionField
      (I := I) (M := M) g gU gB,
    ← deTurckLieConnectionDifferenceDerivCoeffField_add_deTurckLieCovariantDerivativeInsertionField
      (I := I) (M := M) g gU g,
    lieCorrectionZero_decomp (I := I) (M := M) g gT gB,
    lieCorrectionZero_decomp (I := I) (M := M) g gT g,
    lieCorrectionZero_decomp (I := I) (M := M) g gU gB,
    lieCorrectionZero_decomp (I := I) (M := M) g gU g]
  module

theorem exists_deTurckLieCoefficient_backgroundDifference_covariantJetNormSq_two_tame_bound
    (hDim : Module.finrank ℝ E = 3)
    (g gB : SmoothRiemannianMetric I M) :
    ∃ ρ : ℝ, ∃ B0 B1 : ℝ → ℝ,
      0 < ρ ∧
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B0 R) ∧
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B1 R) ∧
      ∀ (gT gU : SmoothRiemannianMetric I M)
        (T U : SmoothCcTensor g 0 2)
        (_hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        (_hU : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g U x u v =
            ccTensorBilin (I := I) g U x v u)
        (_hTtie : ∀ (x : M) (u v : TangentSpace I x),
          gT.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g T x u v)
        (_hUtie : ∀ (x : M) (u v : TangentSpace I x),
          gU.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g U x u v)
        {δ : ℝ} (_hδ_le : δ ≤ (1 : ℝ) / 3) (_hδ0 : 0 ≤ δ)
        (_hδT : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ)
        (_hδU : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g U) δ),
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ ρ →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ ≤ ρ →
        ∀ (R A D2 D3 : ℝ),
        0 ≤ R → 0 ≤ A → 0 ≤ D2 → 0 ≤ D3 →
        covariantJetNormSq (I := I) (M := M) g 2 T ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 U ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 T ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 U ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 (T - U) ≤ D2 ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 (T - U) ≤ D3 ^ 2 →
      let N := ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (T - U)‖
      covariantJetNormSq (I := I) (M := M) g 2
          (((deTurckLieCoeffField (I := I) (M := M) g gT gB +
                lieCorrectionZeroField (I := I) (M := M) g gT gB) -
              (deTurckLieCoeffField (I := I) (M := M) g gT g +
                lieCorrectionZeroField (I := I) (M := M) g gT g)) -
            ((deTurckLieCoeffField (I := I) (M := M) g gU gB +
                lieCorrectionZeroField (I := I) (M := M) g gU gB) -
              (deTurckLieCoeffField (I := I) (M := M) g gU g +
                lieCorrectionZeroField (I := I) (M := M) g gU g))) ≤
        (B0 R * D3 + B1 R * D2 + B1 R * A * D2 +
          B1 R * N + B1 R * A * N) ^ 2 := by
  obtain ⟨ρa, Ba0, Ba1, hρa, hBa0, hBa1, hDLa⟩ :=
    exists_deTurckLieConnectionDifferenceDerivCoeffField_background_difference_jet_two_difference_bound (I := I) (M := M) hDim g gB
  obtain ⟨Bb, hBb, hDLb⟩ :=
    exists_deTurckLieInsertionCorrection_covariantJetNormSq_tame_difference_bound (I := I) (M := M) hDim g gB
  obtain ⟨ρm, Bm0, Bm1, hρm, hBm0, hBm1, hAMix⟩ :=
    exists_lieCorrectionZeroMixedConnection_backgroundDifference_jet_bound hDim g gB (Or.inr rfl)
  let ρ : ℝ := min ρa ρm
  let B0 : ℝ → ℝ := fun R => Ba0 R + Bb R + Bm0
  let B1 : ℝ → ℝ := fun R => Ba1 R + Bb R + Bm1
  have hρ : 0 < ρ := lt_min hρa hρm
  refine ⟨ρ, B0, B1, hρ, ?_, ?_, ?_⟩
  · intro R hR
    exact add_nonneg (add_nonneg (hBa0 R hR) (hBb R hR)) hBm0
  · intro R hR
    exact add_nonneg (add_nonneg (hBa1 R hR) (hBb R hR)) hBm1
  · intro gT gU T U hT hU hTtie hUtie δ hδ_le hδ0 hδT hδU
      hTHs hUHs R A D2 D3 hR hA hD2 hD3 hT2 hU2 hT3 hU3 hTU2 hTU3
    dsimp only
    let N : ℝ :=
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (T - U)‖
    let X : SmoothCcTensor g 2 2 :=
      (deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g gT gB -
          deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g gT g) -
        (deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g gU gB -
          deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g gU g)
    let Y : SmoothCcTensor g 2 2 :=
      ((deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g gT gB -
            deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g gT g) +
          (lieCorrectionZeroInsertion (I := I) (M := M) g gT gB -
            lieCorrectionZeroInsertion (I := I) (M := M) g gT g)) -
        ((deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g gU gB -
            deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g gU g) +
          (lieCorrectionZeroInsertion (I := I) (M := M) g gU gB -
            lieCorrectionZeroInsertion (I := I) (M := M) g gU g))
    let Z : SmoothCcTensor g 2 2 :=
      (lieCorrectionZeroMixedConnection (I := I) (M := M) g gT gB -
          lieCorrectionZeroMixedConnection (I := I) (M := M) g gT g) -
        (lieCorrectionZeroMixedConnection (I := I) (M := M) g gU gB -
          lieCorrectionZeroMixedConnection (I := I) (M := M) g gU g)
    let SX : ℝ :=
      Ba0 R * D3 + Ba1 R * D2 + Ba1 R * A * D2 +
        Ba1 R * N + Ba1 R * A * N
    let SY : ℝ := Bb R * (D3 + D2 + A * D2)
    let SZ : ℝ := Bm0 * D3 + Bm1 * A * N
    have hN : 0 ≤ N := norm_nonneg _
    have hBa0R : 0 ≤ Ba0 R := hBa0 R hR
    have hBa1R : 0 ≤ Ba1 R := hBa1 R hR
    have hBbR : 0 ≤ Bb R := hBb R hR
    have hSX : 0 ≤ SX := by dsimp only [SX]; positivity
    have hSY : 0 ≤ SY := by dsimp only [SY]; positivity
    have hSZ : 0 ≤ SZ := by dsimp only [SZ]; positivity
    have hTHsa : ‖ccTensorToHs (I := I) (M := M) g 2
        (2 : ℝ) T‖ ≤ ρa := hTHs.trans (min_le_left _ _)
    have hUHsa : ‖ccTensorToHs (I := I) (M := M) g 2
        (2 : ℝ) U‖ ≤ ρa := hUHs.trans (min_le_left _ _)
    have hTHsm : ‖ccTensorToHs (I := I) (M := M) g 2
        (2 : ℝ) T‖ ≤ ρm := hTHs.trans (min_le_right _ _)
    have hUHsm : ‖ccTensorToHs (I := I) (M := M) g 2
        (2 : ℝ) U‖ ≤ ρm := hUHs.trans (min_le_right _ _)
    have hX : covariantJetNormSq (I := I) (M := M) g 2 X ≤ SX ^ 2 := by
      simpa only [X, SX, N] using
        hDLa gT gU T U hT hU hTtie hUtie hδ_le hδ0 hδT hδU
          hTHsa hUHsa R A D2 D3 hR hA hD2 hD3 hT2 hU2 hT3
          hTU2 hTU3
    have hY : covariantJetNormSq (I := I) (M := M) g 2 Y ≤ SY ^ 2 := by
      simpa only [Y, SY] using
        hDLb gT gU T U hT hU hTtie hUtie
          hδ_le hδ0 hδT hδ_le hδ0 hδU
          R A D2 D3 hR hA hD2 hD3 hT2 hU2 hT3 hU3 hTU2 hTU3
    have hZ : covariantJetNormSq (I := I) (M := M) g 2 Z ≤ SZ ^ 2 := by
      simpa only [Z, SZ, N] using
        hAMix gT gU T U hTtie hUtie hTHsm hUHsm
          A D3 hA hD3 hT3 hTU3
    have hsplit :
        ((deTurckLieCoeffField (I := I) (M := M) g gT gB +
              lieCorrectionZeroField (I := I) (M := M) g gT gB) -
            (deTurckLieCoeffField (I := I) (M := M) g gT g +
              lieCorrectionZeroField (I := I) (M := M) g gT g)) -
          ((deTurckLieCoeffField (I := I) (M := M) g gU gB +
              lieCorrectionZeroField (I := I) (M := M) g gU gB) -
            (deTurckLieCoeffField (I := I) (M := M) g gU g +
              lieCorrectionZeroField (I := I) (M := M) g gU g)) =
        (X + Y) + Z := by
      simpa only [X, Y, Z] using
        deTurckLieCoefficient_backgroundDifference_split (I := I) (M := M) g gT gU gB
    rw [hsplit]
    have hxy := covariantJetNormSq_add_le_sq g hSX hSY hX hY
    have hxyz := covariantJetNormSq_add_le_sq g (add_nonneg hSX hSY) hSZ hxy hZ
    refine hxyz.trans (pow_le_pow_left₀ (by positivity) ?_ 2)
    dsimp only [B0, B1, SX, SY, SZ]
    linarith only [show 0 ≤ Bm1 * (D2 + A * D2 + N) by positivity,
      show 0 ≤ Bb R * (N + A * N) by positivity]

end DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral
