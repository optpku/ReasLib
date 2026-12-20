/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.RicciDeTurckPairing.MetricDifference
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.RicciDeTurckPairing.LinearTerms
import ReasLib.Geometry.DifferentialGeometry.Analysis.Estimates.QuarticInterpolation
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.TensorHilbert.CovariantJet.Interpolation
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.TensorHilbert.LieCorrection.ZeroOrder.ReindexedPureTraceCovariantJet
open DifferentialGeometry.Analysis.Spectral (pureTrace reindexedPureTrace)

noncomputable section

open Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

open DifferentialGeometry.Analysis (three_term_sq_le_weighted_product)
open DifferentialGeometry.Analysis.Spectral
  (ccOperatorFieldComp ccTensorToHs ccTensorToHs_smul deTurckLieTopOrderPairingFamily
    lieCorrectionZeroMixedConnection lieCorrectionZeroRiemann lieCorrectionZeroVectorBundle pureTrace
    slotExtend slotExtendIter slotExtend_sub)
open DifferentialGeometry.Integral.Connection
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.PDE.DeTurck.RicciLinearization
open DifferentialGeometry.Analysis.Spectral.MetricRealization

variable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

/- Keep the squared jet estimate until the last step. The ordinary bound
uses the third jet directly, and the tame bound interpolates it between
the second and fourth jets before applying the same estimate. -/
private theorem exists_mixedConnectionHalf_sq_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    MetricPathCoefficient.HasUniformJetDifferenceBound
      (RicciDeTurckLowOrder.mixedConnectionHalfAlongPath g) 2
      (fun A D N => ((1 + A) ^ 2 * (1 + A) ^ 2) * (D ^ 2 + N ^ 2)) := by
  obtain ⟨Ca1, hCa1, happ1⟩ := exists_covariantJetNormSq_two_operatorFieldComposition_le (I := I) (M := M) hDim g 2 4 2
  obtain ⟨Ca2, hCa2, happ2⟩ := exists_covariantJetNormSq_two_operatorFieldComposition_le (I := I) (M := M) hDim g 2 6 4
  obtain ⟨Ca3, hCa3, happ3⟩ := exists_covariantJetNormSq_two_operatorFieldComposition_le (I := I) (M := M) hDim g 2 3 6
  obtain ⟨Ca4, hCa4, happ4⟩ := exists_covariantJetNormSq_two_operatorFieldComposition_le (I := I) (M := M) hDim g 2 5 3
  obtain ⟨ρ, hρ0, traceBounds⟩ := pureTrace_h2_bounds hDim g
  obtain ⟨Ct2, Bt2, hCt2, hBt2, ht2⟩ := traceBounds 2
  obtain ⟨Ct3, Bt3, hCt3, hBt3, ht3⟩ := traceBounds 3
  obtain ⟨Ct4, Bt4, hCt4, hBt4, ht4⟩ := traceBounds 4
  obtain ⟨B0m, B1m, hB0m, hB1m, hmcdp⟩ :=
    RicciDeTurckLowOrder.mcd_pair_h2 (I := I) (M := M) hDim g
      (δ₀ := (1 : ℝ) / 3) (by norm_num) (by norm_num)
  obtain ⟨Bm, hBm, hmcdb⟩ :=
    RicciDeTurckLowOrder.metric_connection_difference_coefficient_sobolev_two_bound (I := I) (M := M) hDim g
      (δ₀ := (1 : ℝ) / 3) (by norm_num) (by norm_num)
  set fr : ℝ := (Module.finrank ℝ E : ℝ) with hfrdef
  have hfr : 0 ≤ fr := Nat.cast_nonneg _
  have hfr2 : (0 : ℝ) ≤ fr ^ 2 := sq_nonneg _
  have hfr3 : (0 : ℝ) ≤ fr ^ 3 := pow_nonneg hfr 3
  let S5b : ℝ → ℝ := fun R => fr ^ 2 * (Bm R) ^ 2
  let E3b : ℝ → ℝ := fun R => fr ^ 3 * (Bm R) ^ 2
  let S4b : ℝ → ℝ := fun R => Ca4 * Bt3 ^ 2 * S5b R
  let S3b : ℝ → ℝ := fun R => Ca3 * E3b R * S4b R
  let S2b : ℝ → ℝ := fun R => Ca2 * Bt4 ^ 2 * S3b R
  let M5 : ℝ → ℝ := fun R => 2 * (B0m R + B1m R) ^ 2 + 2 * (B1m R) ^ 2
  let D5c : ℝ → ℝ := fun R => fr ^ 2 * M5 R
  let E3d : ℝ → ℝ := fun R => fr ^ 3 * M5 R
  let K4 : ℝ → ℝ := fun R => Ca4 * Ct3 ^ 2 * S5b R
  let K5 : ℝ → ℝ := fun R => Ca4 * Bt3 ^ 2 * D5c R
  let K3 : ℝ → ℝ := fun R => Ca3 * E3d R * S4b R
  let K34 : ℝ → ℝ := fun R => Ca3 * E3b R * (2 * (K4 R + K5 R))
  let K2 : ℝ → ℝ := fun R => Ca2 * Ct4 ^ 2 * S3b R
  let K23 : ℝ → ℝ := fun R => Ca2 * Bt4 ^ 2 * (2 * (K3 R + K34 R))
  let K1 : ℝ → ℝ := fun R => Ca1 * Ct2 ^ 2 * S2b R
  let K12 : ℝ → ℝ := fun R => Ca1 * Bt2 ^ 2 * (2 * (K2 R + K23 R))
  let Bh : ℝ → ℝ := fun R => 2 * (K1 R + K12 R)
  have hS5b : ∀ R : ℝ, 0 ≤ R → 0 ≤ S5b R := fun R hR =>
    mul_nonneg hfr2 (sq_nonneg _)
  have hE3b : ∀ R : ℝ, 0 ≤ R → 0 ≤ E3b R := fun R hR =>
    mul_nonneg hfr3 (sq_nonneg _)
  have hS4b : ∀ R : ℝ, 0 ≤ R → 0 ≤ S4b R := fun R hR =>
    mul_nonneg (mul_nonneg hCa4 (sq_nonneg _)) (hS5b R hR)
  have hS3b : ∀ R : ℝ, 0 ≤ R → 0 ≤ S3b R := fun R hR =>
    mul_nonneg (mul_nonneg hCa3 (hE3b R hR)) (hS4b R hR)
  have hS2b : ∀ R : ℝ, 0 ≤ R → 0 ≤ S2b R := fun R hR =>
    mul_nonneg (mul_nonneg hCa2 (sq_nonneg _)) (hS3b R hR)
  have hM5 : ∀ R : ℝ, 0 ≤ R → 0 ≤ M5 R := fun R hR => by
    have h1 : (0 : ℝ) ≤ 2 * (B0m R + B1m R) ^ 2 := by positivity
    have h2 : (0 : ℝ) ≤ 2 * (B1m R) ^ 2 := by positivity
    simp only [M5]
    exact add_nonneg h1 h2
  have hD5c : ∀ R : ℝ, 0 ≤ R → 0 ≤ D5c R := fun R hR =>
    mul_nonneg hfr2 (hM5 R hR)
  have hE3d : ∀ R : ℝ, 0 ≤ R → 0 ≤ E3d R := fun R hR =>
    mul_nonneg hfr3 (hM5 R hR)
  have hK4 : ∀ R : ℝ, 0 ≤ R → 0 ≤ K4 R := fun R hR =>
    mul_nonneg (mul_nonneg hCa4 (sq_nonneg _)) (hS5b R hR)
  have hK5 : ∀ R : ℝ, 0 ≤ R → 0 ≤ K5 R := fun R hR =>
    mul_nonneg (mul_nonneg hCa4 (sq_nonneg _)) (hD5c R hR)
  have hK3 : ∀ R : ℝ, 0 ≤ R → 0 ≤ K3 R := fun R hR =>
    mul_nonneg (mul_nonneg hCa3 (hE3d R hR)) (hS4b R hR)
  have hK34 : ∀ R : ℝ, 0 ≤ R → 0 ≤ K34 R := fun R hR =>
    mul_nonneg (mul_nonneg hCa3 (hE3b R hR))
      (mul_nonneg (by norm_num) (add_nonneg (hK4 R hR) (hK5 R hR)))
  have hK2 : ∀ R : ℝ, 0 ≤ R → 0 ≤ K2 R := fun R hR =>
    mul_nonneg (mul_nonneg hCa2 (sq_nonneg _)) (hS3b R hR)
  have hK23 : ∀ R : ℝ, 0 ≤ R → 0 ≤ K23 R := fun R hR =>
    mul_nonneg (mul_nonneg hCa2 (sq_nonneg _))
      (mul_nonneg (by norm_num) (add_nonneg (hK3 R hR) (hK34 R hR)))
  have hK1 : ∀ R : ℝ, 0 ≤ R → 0 ≤ K1 R := fun R hR =>
    mul_nonneg (mul_nonneg hCa1 (sq_nonneg _)) (hS2b R hR)
  have hK12 : ∀ R : ℝ, 0 ≤ R → 0 ≤ K12 R := fun R hR =>
    mul_nonneg (mul_nonneg hCa1 (sq_nonneg _))
      (mul_nonneg (by norm_num) (add_nonneg (hK2 R hR) (hK23 R hR)))
  have hBhnn : ∀ R : ℝ, 0 ≤ R → 0 ≤ Bh R := fun R hR => by
    simp only [Bh]
    exact mul_nonneg (by norm_num) (add_nonneg (hK1 R hR) (hK12 R hR))
  refine ⟨ρ, Bh, hρ0, hBhnn, ?_⟩
  intro T U hT hU δ hδ_le hδ0 hδT hδU hδZ
    R A D3 N hR hA hD3 hN hT2 hU2 hT3 hU3 hTU3
    hTn hUn hTUn s hs σlast
  dsimp only [RicciDeTurckLowOrder.mixedConnectionHalfAlongPath, MetricPathCoefficient.along]
  have hδ_lt : δ < 1 := lt_of_le_of_lt hδ_le (by norm_num)
  set gmT : SmoothRiemannianMetric I M :=
    metricPerturbationPath (I := I) g T 0 hδT hδZ s with hgmT
  set gmU : SmoothRiemannianMetric I M :=
    metricPerturbationPath (I := I) g U 0 hδU hδZ s with hgmU
  set P : SmoothCcTensor g 0 2 := s • T with hcP
  set Q : SmoothCcTensor g 0 2 := s • U with hcQ
  obtain ⟨hPsymm, hPtie, hδP, hP2, hP3, hPn⟩ :=
    MetricPathCoefficient.radial_bounds g T hT hδ_lt hδT hδZ hT2 hT3 hTn hs
  obtain ⟨hQsymm, hQtie, hδQ, hQ2, hQ3, hQn⟩ :=
    MetricPathCoefficient.radial_bounds g U hU hδ_lt hδU hδZ hU2 hU3 hUn hs
  obtain ⟨hPQ3, hPQn⟩ := MetricPathCoefficient.radial_sub_bounds hs hTU3 hTUn
  have hPQ2 : covariantJetNormSq g 2 (P - Q) ≤ D3 ^ 2 :=
    (covariantJetNormSq_mono g (by norm_num : (2 : ℕ) ≤ 3) (P - Q)).trans hPQ3
  set pl2 : ℝ := (1 + A) ^ 2 with hpl2
  have hpl21 : (1 : ℝ) ≤ pl2 := by
    rw [hpl2]
    simpa only [one_pow] using
      pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1)
        (le_add_of_nonneg_right hA) 2
  have hpl20 : 0 ≤ pl2 := le_trans zero_le_one hpl21
  have hplA2 : A ^ 2 ≤ pl2 := by
    rw [hpl2]
    exact pow_le_pow_left₀ hA (le_add_of_nonneg_left (by norm_num)) 2
  set u : ℝ := D3 ^ 2 + N ^ 2 with hu
  have hu0 : 0 ≤ u := by
    rw [hu]
    positivity
  have hD3le : D3 ^ 2 ≤ u := by
    rw [hu]
    exact le_add_of_nonneg_right (sq_nonneg N)
  have hD3u : D3 ^ 2 ≤ pl2 * u := by
    calc D3 ^ 2 ≤ u := hD3le
      _ = 1 * u := (one_mul u).symm
      _ ≤ pl2 * u := mul_le_mul_of_nonneg_right hpl21 hu0
  have hNu : N ^ 2 ≤ u := by
    rw [hu]
    exact le_add_of_nonneg_left (sq_nonneg D3)
  set mcdT : SmoothCcTensor g 0 3 :=
    metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g gmT g with hmT
  set mcdU : SmoothCcTensor g 0 3 :=
    metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g gmU g with hmU
  have hmbT : covariantJetNormSq (I := I) (M := M) g 2 mcdT ≤ (Bm R) ^ 2 * pl2 := by
    have h := hmcdb gmT P hPsymm hPtie hδ_le hδ0 hδP R A hR hA hP2 hP3
    rw [hmT]
    refine h.trans (le_of_eq ?_)
    rw [hpl2]
    ring
  have hmbU : covariantJetNormSq (I := I) (M := M) g 2 mcdU ≤ (Bm R) ^ 2 * pl2 := by
    have h := hmcdb gmU Q hQsymm hQtie hδ_le hδ0 hδQ R A hR hA hQ2 hQ3
    rw [hmU]
    refine h.trans (le_of_eq ?_)
    rw [hpl2]
    ring
  have hmpd : covariantJetNormSq (I := I) (M := M) g 2 (mcdT - mcdU) ≤
      M5 R * (pl2 * u) := by
    have h := hmcdp gmT gmU P Q hPsymm hQsymm hPtie hQtie
      hδ_le hδ0 hδP hδ_le hδ0 hδQ R A D3 D3 hR hA hD3 hD3 hQ2 hP3 hPQ2 hPQ3
    rw [hmT, hmU]
    refine h.trans ?_
    have hstep : (B0m R * D3 + B1m R * D3 + B1m R * A * D3) ^ 2 ≤
        2 * (B0m R + B1m R) ^ 2 * D3 ^ 2 +
          2 * (B1m R) ^ 2 * (A ^ 2 * D3 ^ 2) := by
      have hre : B0m R * D3 + B1m R * D3 + B1m R * A * D3 =
          (B0m R + B1m R) * D3 + B1m R * A * D3 := by ring
      rw [hre]
      have hsq : ((B0m R + B1m R) * D3 + B1m R * A * D3) ^ 2 ≤
          2 * (((B0m R + B1m R) * D3) ^ 2 + (B1m R * A * D3) ^ 2) :=
        add_sq_le
      rw [mul_add] at hsq
      refine hsq.trans (le_of_eq ?_)
      ring
    refine hstep.trans ?_
    have hA2D : A ^ 2 * D3 ^ 2 ≤ pl2 * u := by
      have h1 : A ^ 2 * D3 ^ 2 ≤ pl2 * D3 ^ 2 :=
        mul_le_mul_of_nonneg_right hplA2 (sq_nonneg _)
      have h2 : pl2 * D3 ^ 2 ≤ pl2 * u :=
        mul_le_mul_of_nonneg_left hD3le hpl20
      exact h1.trans h2
    have e1 : 2 * (B0m R + B1m R) ^ 2 * D3 ^ 2 ≤
        2 * (B0m R + B1m R) ^ 2 * (pl2 * u) :=
      mul_le_mul_of_nonneg_left hD3u (by positivity)
    have e2 : 2 * (B1m R) ^ 2 * (A ^ 2 * D3 ^ 2) ≤
        2 * (B1m R) ^ 2 * (pl2 * u) :=
      mul_le_mul_of_nonneg_left hA2D (by positivity)
    have hM5eq : M5 R * (pl2 * u) =
        2 * (B0m R + B1m R) ^ 2 * (pl2 * u) +
          2 * (B1m R) ^ 2 * (pl2 * u) := by
      simp only [M5]
      ring
    rw [hM5eq]
    exact add_le_add e1 e2
  have hPQsq : ‖ccTensorToHs g 2 2 (P - Q)‖ ^ 2 ≤ u :=
    (pow_le_pow_left₀ (norm_nonneg _) hPQn 2).trans hNu
  obtain ⟨htp2', htb2'⟩ := ht2.pair_le P Q gmT gmU hPtie hQtie hPn hQn hPQsq
  obtain ⟨htp3', htb3'⟩ := ht3.pair_le P Q gmT gmU hPtie hQtie hPn hQn hPQsq
  obtain ⟨htp4', htb4'⟩ := ht4.pair_le P Q gmT gmU hPtie hQtie hPn hQn hPQsq
  set S5T : SmoothCcTensor g 2 5 :=
    slotExtendIter (I := I) (M := M) g 0 3 2 mcdT with hS5Tdef
  set S5U : SmoothCcTensor g 2 5 :=
    slotExtendIter (I := I) (M := M) g 0 3 2 mcdU with hS5Udef
  set S4T : SmoothCcTensor g 2 3 :=
    ccOperatorFieldComp (I := I) (M := M) g 2 5 3
      (reindexedPureTrace g gmT 3 DifferentialGeometry.Analysis.Spectral.LieCorrectionZeroFiberOperators.lieCorrectionZeroMixedConnectionPermutationCycleZeroOneFour) S5T
    with hS4Tdef
  set S4U : SmoothCcTensor g 2 3 :=
    ccOperatorFieldComp (I := I) (M := M) g 2 5 3
      (reindexedPureTrace g gmU 3 DifferentialGeometry.Analysis.Spectral.LieCorrectionZeroFiberOperators.lieCorrectionZeroMixedConnectionPermutationCycleZeroOneFour) S5U
    with hS4Udef
  set E3T : SmoothCcTensor g 3 6 :=
    slotExtendIter (I := I) (M := M) g 0 3 3 mcdT with hE3Tdef
  set E3U : SmoothCcTensor g 3 6 :=
    slotExtendIter (I := I) (M := M) g 0 3 3 mcdU with hE3Udef
  set S3T : SmoothCcTensor g 2 6 :=
    ccOperatorFieldComp (I := I) (M := M) g 2 3 6 E3T S4T with hS3Tdef
  set S3U : SmoothCcTensor g 2 6 :=
    ccOperatorFieldComp (I := I) (M := M) g 2 3 6 E3U S4U with hS3Udef
  set S2T : SmoothCcTensor g 2 4 :=
    ccOperatorFieldComp (I := I) (M := M) g 2 6 4
      (reindexedPureTrace g gmT 4 DifferentialGeometry.Analysis.Spectral.LieCorrectionZeroFiberOperators.lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoThreeOne) S3T
    with hS2Tdef
  set S2U : SmoothCcTensor g 2 4 :=
    ccOperatorFieldComp (I := I) (M := M) g 2 6 4
      (reindexedPureTrace g gmU 4 DifferentialGeometry.Analysis.Spectral.LieCorrectionZeroFiberOperators.lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoThreeOne) S3U
    with hS2Udef
  have hHalfT : lieCorrectionZeroMixedConnectionHalfExpansion (I := I) (M := M) g gmT g σlast =
      ccOperatorFieldComp (I := I) (M := M) g 2 4 2
        (reindexedPureTrace g gmT 2 σlast) S2T := rfl
  have hHalfU : lieCorrectionZeroMixedConnectionHalfExpansion (I := I) (M := M) g gmU g σlast =
      ccOperatorFieldComp (I := I) (M := M) g 2 4 2
        (reindexedPureTrace g gmU 2 σlast) S2U := rfl
  have hS5T2 : covariantJetNormSq (I := I) (M := M) g 2 S5T ≤ S5b R * pl2 := by
    rw [hS5Tdef]
    have h0 : slotExtendIter (I := I) (M := M) g 0 3 2 mcdT =
        slotExtend (I := I) (M := M) g 1 4
          (slotExtend (I := I) (M := M) g 0 3 mcdT) := rfl
    rw [h0]
    calc
      covariantJetNormSq (I := I) (M := M) g 2
          (slotExtend (I := I) (M := M) g 1 4
            (slotExtend (I := I) (M := M) g 0 3 mcdT)) ≤
        fr * covariantJetNormSq (I := I) (M := M) g 2
          (slotExtend (I := I) (M := M) g 0 3 mcdT) :=
        covariantJetNormSq_slotExtend_le (I := I) (M := M) g 1 4 _
      _ ≤ fr * (fr * covariantJetNormSq (I := I) (M := M) g 2 mcdT) :=
        mul_le_mul_of_nonneg_left
          (covariantJetNormSq_slotExtend_le (I := I) (M := M) g 0 3 _) hfr
      _ ≤ fr * (fr * ((Bm R) ^ 2 * pl2)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hmbT hfr) hfr
      _ = S5b R * pl2 := by
        simp only [S5b]
        ring
  have hE3T2 : covariantJetNormSq (I := I) (M := M) g 2 E3T ≤ E3b R * pl2 := by
    rw [hE3Tdef]
    have h0 : slotExtendIter (I := I) (M := M) g 0 3 3 mcdT =
        slotExtend (I := I) (M := M) g 2 5
          (slotExtend (I := I) (M := M) g 1 4
            (slotExtend (I := I) (M := M) g 0 3 mcdT)) := rfl
    rw [h0]
    calc
      covariantJetNormSq (I := I) (M := M) g 2
          (slotExtend (I := I) (M := M) g 2 5
            (slotExtend (I := I) (M := M) g 1 4
              (slotExtend (I := I) (M := M) g 0 3 mcdT))) ≤
        fr * covariantJetNormSq (I := I) (M := M) g 2
          (slotExtend (I := I) (M := M) g 1 4
            (slotExtend (I := I) (M := M) g 0 3 mcdT)) :=
        covariantJetNormSq_slotExtend_le (I := I) (M := M) g 2 5 _
      _ ≤ fr * (fr * covariantJetNormSq (I := I) (M := M) g 2
          (slotExtend (I := I) (M := M) g 0 3 mcdT)) :=
        mul_le_mul_of_nonneg_left
          (covariantJetNormSq_slotExtend_le (I := I) (M := M) g 1 4 _) hfr
      _ ≤ fr * (fr * (fr * covariantJetNormSq (I := I) (M := M) g 2 mcdT)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left
            (covariantJetNormSq_slotExtend_le (I := I) (M := M) g 0 3 _) hfr) hfr
      _ ≤ fr * (fr * (fr * ((Bm R) ^ 2 * pl2))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hmbT hfr) hfr) hfr
      _ = E3b R * pl2 := by
        simp only [E3b]
        ring
  have hE3U2 : covariantJetNormSq (I := I) (M := M) g 2 E3U ≤ E3b R * pl2 := by
    rw [hE3Udef]
    have h0 : slotExtendIter (I := I) (M := M) g 0 3 3 mcdU =
        slotExtend (I := I) (M := M) g 2 5
          (slotExtend (I := I) (M := M) g 1 4
            (slotExtend (I := I) (M := M) g 0 3 mcdU)) := rfl
    rw [h0]
    calc
      covariantJetNormSq (I := I) (M := M) g 2
          (slotExtend (I := I) (M := M) g 2 5
            (slotExtend (I := I) (M := M) g 1 4
              (slotExtend (I := I) (M := M) g 0 3 mcdU))) ≤
        fr * covariantJetNormSq (I := I) (M := M) g 2
          (slotExtend (I := I) (M := M) g 1 4
            (slotExtend (I := I) (M := M) g 0 3 mcdU)) :=
        covariantJetNormSq_slotExtend_le (I := I) (M := M) g 2 5 _
      _ ≤ fr * (fr * covariantJetNormSq (I := I) (M := M) g 2
          (slotExtend (I := I) (M := M) g 0 3 mcdU)) :=
        mul_le_mul_of_nonneg_left
          (covariantJetNormSq_slotExtend_le (I := I) (M := M) g 1 4 _) hfr
      _ ≤ fr * (fr * (fr * covariantJetNormSq (I := I) (M := M) g 2 mcdU)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left
            (covariantJetNormSq_slotExtend_le (I := I) (M := M) g 0 3 _) hfr) hfr
      _ ≤ fr * (fr * (fr * ((Bm R) ^ 2 * pl2))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hmbU hfr) hfr) hfr
      _ = E3b R * pl2 := by
        simp only [E3b]
        ring
  have hpl2u : 0 ≤ pl2 * u := mul_nonneg hpl20 hu0
  have hS4T2 : covariantJetNormSq (I := I) (M := M) g 2 S4T ≤ S4b R * pl2 := by
    rw [hS4Tdef]
    refine (happ4 _ S5T).trans ?_
    have htr := (covariantJetNormSq_reindexedPureTrace (I := I) (M := M) g gmT 3 2
      DifferentialGeometry.Analysis.Spectral.LieCorrectionZeroFiberOperators.lieCorrectionZeroMixedConnectionPermutationCycleZeroOneFour).le.trans htb3'.1
    calc
      Ca4 * covariantJetNormSq (I := I) (M := M) g 2
          (reindexedPureTrace g gmT 3 DifferentialGeometry.Analysis.Spectral.LieCorrectionZeroFiberOperators.lieCorrectionZeroMixedConnectionPermutationCycleZeroOneFour) *
        covariantJetNormSq (I := I) (M := M) g 2 S5T ≤
        Ca4 * Bt3 ^ 2 * (S5b R * pl2) := by
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left htr hCa4) hS5T2
          (covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g _)
          (mul_nonneg hCa4 (sq_nonneg _))
      _ = S4b R * pl2 := by
        simp only [S4b]
        ring
  have hS3T2 : covariantJetNormSq (I := I) (M := M) g 2 S3T ≤
      S3b R * (pl2 * pl2) := by
    rw [hS3Tdef]
    refine (happ3 E3T S4T).trans ?_
    calc
      Ca3 * covariantJetNormSq (I := I) (M := M) g 2 E3T *
        covariantJetNormSq (I := I) (M := M) g 2 S4T ≤
        Ca3 * (E3b R * pl2) * (S4b R * pl2) := by
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left hE3T2 hCa3) hS4T2
          (covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g _)
          (mul_nonneg hCa3 (mul_nonneg (hE3b R hR) hpl20))
      _ = S3b R * (pl2 * pl2) := by
        simp only [S3b]
        ring
  have hS2T2 : covariantJetNormSq (I := I) (M := M) g 2 S2T ≤
      S2b R * (pl2 * pl2) := by
    rw [hS2Tdef]
    refine (happ2 _ S3T).trans ?_
    have htr := (covariantJetNormSq_reindexedPureTrace (I := I) (M := M) g gmT 4 2
      DifferentialGeometry.Analysis.Spectral.LieCorrectionZeroFiberOperators.lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoThreeOne).le.trans htb4'.1
    calc
      Ca2 * covariantJetNormSq (I := I) (M := M) g 2
          (reindexedPureTrace g gmT 4 DifferentialGeometry.Analysis.Spectral.LieCorrectionZeroFiberOperators.lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoThreeOne) *
        covariantJetNormSq (I := I) (M := M) g 2 S3T ≤
        Ca2 * Bt4 ^ 2 * (S3b R * (pl2 * pl2)) := by
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left htr hCa2) hS3T2
          (covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g _)
          (mul_nonneg hCa2 (sq_nonneg _))
      _ = S2b R * (pl2 * pl2) := by
        simp only [S2b]
        ring
  have hdel5 : S5T - S5U =
      slotExtend (I := I) (M := M) g 1 4
        (slotExtend (I := I) (M := M) g 0 3 (mcdT - mcdU)) := by
    rw [hS5Tdef, hS5Udef,
      show slotExtendIter (I := I) (M := M) g 0 3 2 mcdT =
        slotExtend (I := I) (M := M) g 1 4
          (slotExtend (I := I) (M := M) g 0 3 mcdT) from rfl,
      show slotExtendIter (I := I) (M := M) g 0 3 2 mcdU =
        slotExtend (I := I) (M := M) g 1 4
          (slotExtend (I := I) (M := M) g 0 3 mcdU) from rfl,
      slotExtend_sub, slotExtend_sub]
  have hd5 : covariantJetNormSq (I := I) (M := M) g 2 (S5T - S5U) ≤
      D5c R * (pl2 * u) := by
    rw [hdel5]
    calc
      covariantJetNormSq (I := I) (M := M) g 2
          (slotExtend (I := I) (M := M) g 1 4
            (slotExtend (I := I) (M := M) g 0 3 (mcdT - mcdU))) ≤
        fr * covariantJetNormSq (I := I) (M := M) g 2
          (slotExtend (I := I) (M := M) g 0 3 (mcdT - mcdU)) :=
        covariantJetNormSq_slotExtend_le (I := I) (M := M) g 1 4 _
      _ ≤ fr * (fr * covariantJetNormSq (I := I) (M := M) g 2 (mcdT - mcdU)) :=
        mul_le_mul_of_nonneg_left
          (covariantJetNormSq_slotExtend_le (I := I) (M := M) g 0 3 _) hfr
      _ ≤ fr * (fr * (M5 R * (pl2 * u))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hmpd hfr) hfr
      _ = D5c R * (pl2 * u) := by
        simp only [D5c]
        ring
  have htrd3 : covariantJetNormSq (I := I) (M := M) g 2
      (reindexedPureTrace g gmT 3 DifferentialGeometry.Analysis.Spectral.LieCorrectionZeroFiberOperators.lieCorrectionZeroMixedConnectionPermutationCycleZeroOneFour -
        reindexedPureTrace g gmU 3 DifferentialGeometry.Analysis.Spectral.LieCorrectionZeroFiberOperators.lieCorrectionZeroMixedConnectionPermutationCycleZeroOneFour) ≤
      Ct3 ^ 2 * u := by
    rw [reindexedPureTrace_sub, covariantJetNormSq_reindexCoefficientInputSlots]
    exact htp3'
  have hd4 : covariantJetNormSq (I := I) (M := M) g 2 (S4T - S4U) ≤
      2 * (K4 R * (pl2 * u) + K5 R * (pl2 * u)) := by
    rw [hS4Tdef, hS4Udef]
    have htr := (covariantJetNormSq_reindexedPureTrace (I := I) (M := M) g gmU 3 2
      DifferentialGeometry.Analysis.Spectral.LieCorrectionZeroFiberOperators.lieCorrectionZeroMixedConnectionPermutationCycleZeroOneFour).le.trans htb3'.2
    calc
      covariantJetNormSq (I := I) (M := M) g 2 (_ - _) ≤
          2 * (Ca4 * (Ct3 ^ 2 * u) * (S5b R * pl2) +
            Ca4 * Bt3 ^ 2 * (D5c R * (pl2 * u))) :=
        covariantJetNormSq_operatorFieldComposition_sub_le hCa4 hCa4 happ4 happ4
          htrd3 hS5T2 htr hd5
      _ = 2 * (K4 R * (pl2 * u) + K5 R * (pl2 * u)) := by
        simp only [K4, K5]
        ring
  have hdelE3 : E3T - E3U =
      slotExtend (I := I) (M := M) g 2 5
        (slotExtend (I := I) (M := M) g 1 4
          (slotExtend (I := I) (M := M) g 0 3 (mcdT - mcdU))) := by
    rw [hE3Tdef, hE3Udef,
      show slotExtendIter (I := I) (M := M) g 0 3 3 mcdT =
        slotExtend (I := I) (M := M) g 2 5
          (slotExtend (I := I) (M := M) g 1 4
            (slotExtend (I := I) (M := M) g 0 3 mcdT)) from rfl,
      show slotExtendIter (I := I) (M := M) g 0 3 3 mcdU =
        slotExtend (I := I) (M := M) g 2 5
          (slotExtend (I := I) (M := M) g 1 4
            (slotExtend (I := I) (M := M) g 0 3 mcdU)) from rfl,
      slotExtend_sub, slotExtend_sub, slotExtend_sub]
  have hdE32 : covariantJetNormSq (I := I) (M := M) g 2 (E3T - E3U) ≤
      E3d R * (pl2 * u) := by
    rw [hdelE3]
    calc
      covariantJetNormSq (I := I) (M := M) g 2
          (slotExtend (I := I) (M := M) g 2 5
            (slotExtend (I := I) (M := M) g 1 4
              (slotExtend (I := I) (M := M) g 0 3 (mcdT - mcdU)))) ≤
        fr * covariantJetNormSq (I := I) (M := M) g 2
          (slotExtend (I := I) (M := M) g 1 4
            (slotExtend (I := I) (M := M) g 0 3 (mcdT - mcdU))) :=
        covariantJetNormSq_slotExtend_le (I := I) (M := M) g 2 5 _
      _ ≤ fr * (fr * covariantJetNormSq (I := I) (M := M) g 2
          (slotExtend (I := I) (M := M) g 0 3 (mcdT - mcdU))) :=
        mul_le_mul_of_nonneg_left
          (covariantJetNormSq_slotExtend_le (I := I) (M := M) g 1 4 _) hfr
      _ ≤ fr * (fr * (fr *
          covariantJetNormSq (I := I) (M := M) g 2 (mcdT - mcdU))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left
            (covariantJetNormSq_slotExtend_le (I := I) (M := M) g 0 3 _) hfr) hfr
      _ ≤ fr * (fr * (fr * (M5 R * (pl2 * u)))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hmpd hfr) hfr) hfr
      _ = E3d R * (pl2 * u) := by
        simp only [E3d]
        ring
  have hd3 : covariantJetNormSq (I := I) (M := M) g 2 (S3T - S3U) ≤
      2 * (K3 R * ((pl2 * pl2) * u) + K34 R * ((pl2 * pl2) * u)) := by
    rw [hS3Tdef, hS3Udef]
    calc
      covariantJetNormSq (I := I) (M := M) g 2 (_ - _) ≤
          2 * (Ca3 * (E3d R * (pl2 * u)) * (S4b R * pl2) +
            Ca3 * (E3b R * pl2) *
              (2 * (K4 R * (pl2 * u) + K5 R * (pl2 * u)))) :=
        covariantJetNormSq_operatorFieldComposition_sub_le hCa3 hCa3 happ3 happ3
          hdE32 hS4T2 hE3U2 hd4
      _ = 2 * (K3 R * ((pl2 * pl2) * u) +
          K34 R * ((pl2 * pl2) * u)) := by
        simp only [K3, K34]
        ring
  have htrd4 : covariantJetNormSq (I := I) (M := M) g 2
      (reindexedPureTrace g gmT 4 DifferentialGeometry.Analysis.Spectral.LieCorrectionZeroFiberOperators.lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoThreeOne -
        reindexedPureTrace g gmU 4 DifferentialGeometry.Analysis.Spectral.LieCorrectionZeroFiberOperators.lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoThreeOne) ≤
      Ct4 ^ 2 * u := by
    rw [reindexedPureTrace_sub, covariantJetNormSq_reindexCoefficientInputSlots]
    exact htp4'
  have hd2 : covariantJetNormSq (I := I) (M := M) g 2 (S2T - S2U) ≤
      2 * (K2 R * ((pl2 * pl2) * u) + K23 R * ((pl2 * pl2) * u)) := by
    rw [hS2Tdef, hS2Udef]
    have htr := (covariantJetNormSq_reindexedPureTrace (I := I) (M := M) g gmU 4 2
      DifferentialGeometry.Analysis.Spectral.LieCorrectionZeroFiberOperators.lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoThreeOne).le.trans htb4'.2
    calc
      covariantJetNormSq (I := I) (M := M) g 2 (_ - _) ≤
          2 * (Ca2 * (Ct4 ^ 2 * u) * (S3b R * (pl2 * pl2)) +
            Ca2 * Bt4 ^ 2 * (2 * (K3 R * ((pl2 * pl2) * u) +
              K34 R * ((pl2 * pl2) * u)))) :=
        covariantJetNormSq_operatorFieldComposition_sub_le hCa2 hCa2 happ2 happ2
          htrd4 hS3T2 htr hd3
      _ = 2 * (K2 R * ((pl2 * pl2) * u) +
          K23 R * ((pl2 * pl2) * u)) := by
        simp only [K2, K23]
        ring
  have htrd2 : covariantJetNormSq (I := I) (M := M) g 2
      (reindexedPureTrace g gmT 2 σlast -
        reindexedPureTrace g gmU 2 σlast) ≤
      Ct2 ^ 2 * u := by
    rw [reindexedPureTrace_sub, covariantJetNormSq_reindexCoefficientInputSlots]
    exact htp2'
  have hhalf : covariantJetNormSq (I := I) (M := M) g 2
      (lieCorrectionZeroMixedConnectionHalfExpansion (I := I) (M := M) g gmT g σlast -
        lieCorrectionZeroMixedConnectionHalfExpansion (I := I) (M := M) g gmU g σlast) ≤
      Bh R * ((pl2 * pl2) * u) := by
    rw [hHalfT, hHalfU]
    have htr := (covariantJetNormSq_reindexedPureTrace (I := I) (M := M) g gmU 2 2
      σlast).le.trans htb2'.2
    calc
      covariantJetNormSq (I := I) (M := M) g 2 (_ - _) ≤
          2 * (Ca1 * (Ct2 ^ 2 * u) * (S2b R * (pl2 * pl2)) +
            Ca1 * Bt2 ^ 2 * (2 * (K2 R * ((pl2 * pl2) * u) +
              K23 R * ((pl2 * pl2) * u)))) :=
        covariantJetNormSq_operatorFieldComposition_sub_le hCa1 hCa1 happ1 happ1
          htrd2 hS2T2 htr hd2
      _ = Bh R * ((pl2 * pl2) * u) := by
        simp only [Bh, K1, K12]
        ring
  exact hhalf

theorem RicciDeTurckLowOrder.mixedConnection_sq_bound (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    (RicciDeTurckLowOrder.mixedConnectionAlongPath g).HasSquaredDifferenceBound :=
  RicciDeTurckLowOrder.mixedConnectionAlongPath_bound g (exists_mixedConnectionHalf_sq_bound hDim g)

theorem RicciDeTurckLowOrder.exists_lieCorrectionZeroMixedConnection_covariantJetNormSq_difference_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    (RicciDeTurckLowOrder.mixedConnectionAlongPath g).HasThirdOrderDifferenceBound :=
  (RicciDeTurckLowOrder.mixedConnection_sq_bound hDim g).thirdOrder

theorem RicciDeTurckLowOrder.exists_lieCorrectionZeroMixedConnection_covariantJetNormSq_tame_difference_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    (RicciDeTurckLowOrder.mixedConnectionAlongPath g).HasTameDifferenceBound :=
  (RicciDeTurckLowOrder.mixedConnection_sq_bound hDim g).tame

theorem RicciDeTurckLowOrder.exists_lieCorrectionZeroRiemann_covariantJetNormSq_difference_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 ≤ C ∧
      ∀ (T U : SmoothCcTensor g 0 2)
        (_hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        (_hU : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g U x u v =
            ccTensorBilin (I := I) g U x v u)
        {δ : ℝ} (_hδ_le : δ ≤ 1 / 3) (_hδ0 : 0 ≤ δ)
        (hδT : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ)
        (hδU : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g U) δ)
        (hδZ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g
            (0 : SmoothCcTensor g 0 2)) δ)
        (D2 D3 N : ℝ),
        0 ≤ D2 → 0 ≤ D3 → 0 ≤ N →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ ρ →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ ≤ ρ →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (T - U)‖ ≤ N →
        ∀ {s : ℝ}, s ∈ Set.Icc (0 : ℝ) 1 →
      covariantJetNormSq (I := I) (M := M) g 2
          (lieCorrectionZeroRiemann (I := I) (M := M) g
              (metricPerturbationPath (I := I) g T 0 hδT hδZ s) -
            lieCorrectionZeroRiemann (I := I) (M := M) g
              (metricPerturbationPath (I := I) g U 0 hδU hδZ s)) ≤
        (C * (D3 + D2 + N)) ^ 2 := by
  obtain ⟨ρ, C, hρ, hC, hriem⟩ :=
    DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral.exists_lieCorrectionZeroRiemann_covariantJetNormSq_difference_bound
      (I := I) (M := M) hDim g
  refine ⟨ρ, C, hρ, hC, ?_⟩
  intro T U hT hU δ hδ_le hδ0 hδT hδU hδZ
    D2 D3 N hD2 hD3 hN hTn hUn hTUn s hs
  have hδ_lt : δ < 1 := lt_of_le_of_lt hδ_le (by norm_num)
  let gmT : SmoothRiemannianMetric I M :=
    metricPerturbationPath (I := I) g T 0 hδT hδZ s
  let gmU : SmoothRiemannianMetric I M :=
    metricPerturbationPath (I := I) g U 0 hδU hδZ s
  let P : SmoothCcTensor g 0 2 := s • T
  let Q : SmoothCcTensor g 0 2 := s • U
  have hPtie := (MetricPathCoefficient.radial_metric g T hδ_lt hδT hδZ hs).1
  have hQtie := (MetricPathCoefficient.radial_metric g U hδ_lt hδU hδZ hs).1
  have hPn := MetricPathCoefficient.radial_sobolev_le hs hTn
  have hQn := MetricPathCoefficient.radial_sobolev_le hs hUn
  have hPQn := MetricPathCoefficient.radial_sub_sobolev_le hs hTUn
  refine (hriem P Q gmT gmU hPtie hQtie hPn hQn).trans ?_
  have hstep : C * ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (P - Q)‖ ≤
      C * N := mul_le_mul_of_nonneg_left hPQn hC
  refine (pow_le_pow_left₀ (mul_nonneg hC (norm_nonneg _)) hstep 2).trans ?_
  have hNle : N ≤ D3 + D2 + N := by linarith
  exact pow_le_pow_left₀ (mul_nonneg hC hN)
    (mul_le_mul_of_nonneg_left hNle hC) 2

theorem RicciDeTurckLowOrder.exists_lieCorrectionZeroRiemann_covariantJetNormSq_tame_difference_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ ρ : ℝ, ∃ B0 B1 : ℝ → ℝ,
      0 < ρ ∧ (∀ R : ℝ, 0 ≤ R → 0 ≤ B0 R) ∧
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B1 R) ∧
      ∀ (T U : SmoothCcTensor g 0 2)
        (_hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        (_hU : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g U x u v =
            ccTensorBilin (I := I) g U x v u)
        {δ : ℝ} (_hδ_le : δ ≤ 1 / 3) (_hδ0 : 0 ≤ δ)
        (hδT : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ)
        (hδU : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g U) δ)
        (hδZ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g
            (0 : SmoothCcTensor g 0 2)) δ)
        (R A A4 D2 D3 D4 N : ℝ),
        0 ≤ R → 0 ≤ A → 0 ≤ A4 → 0 ≤ D2 → 0 ≤ D3 → 0 ≤ D4 → 0 ≤ N →
        covariantJetNormSq (I := I) (M := M) g 2 T ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 U ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 T ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 U ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 4 T ≤ A4 ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 4 U ≤ A4 ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 (T - U) ≤ D2 ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 (T - U) ≤ D3 ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 4 (T - U) ≤ D4 ^ 2 →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ ρ →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ ≤ ρ →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (T - U)‖ ≤ N →
        ∀ {s : ℝ}, s ∈ Set.Icc (0 : ℝ) 1 →
      covariantJetNormSq (I := I) (M := M) g 2
          (lieCorrectionZeroRiemann (I := I) (M := M) g
              (metricPerturbationPath (I := I) g T 0 hδT hδZ s) -
            lieCorrectionZeroRiemann (I := I) (M := M) g
              (metricPerturbationPath (I := I) g U 0 hδU hδZ s)) ≤
        (B0 R * (1 + A) * (D4 + D3 + D2 + N) +
          B1 R * A4 * (D3 + N)) ^ 2 := by
  obtain ⟨ρ, C, hρ, hC, hriem⟩ :=
    RicciDeTurckLowOrder.exists_lieCorrectionZeroRiemann_covariantJetNormSq_difference_bound hDim g
  refine ⟨ρ, fun _ => C, fun _ => 0, hρ, fun _ _ => hC, fun _ _ => le_rfl, ?_⟩
  intro T U hT hU δ hδ_le hδ0 hδT hδU hδZ R A A4 D2 D3 D4 N
    hR hA hA4 hD2 hD3 hD4 hN _ _ _ _ _ _ _ _ _ hTn hUn hTUn s hs
  refine (hriem T U hT hU hδ_le hδ0 hδT hδU hδZ
    D2 D3 N hD2 hD3 hN hTn hUn hTUn hs).trans ?_
  rw [zero_mul, zero_mul, add_zero]
  apply pow_le_pow_left₀ (by positivity)
  exact mul_le_mul
    (le_mul_of_one_le_right hC (le_add_of_nonneg_right hA))
    (by linarith) (by positivity) (by positivity)

end DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

end
