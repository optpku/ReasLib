/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Solution.Lipschitz
import ReasLib.Geometry.DifferentialGeometry.Analysis.Estimates.QuarticInterpolation
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.TensorHilbert.CovariantJet.Interpolation
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.TensorHilbert.CovariantJet.Naturality
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.TensorHilbert.OperatorField.JetDifference
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.TensorHilbert.OperatorField.JetProduct
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.TensorHilbert.LieCorrection.ZeroOrder.ReindexedPureTraceCovariantJet
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Coefficients.SecondOrderLipschitzBounds

section

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold DifferentialGeometry.Tensor0SBundle
open scoped BigOperators Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

open DifferentialGeometry.Analysis (sq_add_sq_le_sq_add_of_nonneg three_term_sq_le_weighted_product)
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.Integral.Connection
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.PDE.DeTurck.RicciLinearization
open DifferentialGeometry.Analysis.Spectral.DeTurck
open DifferentialGeometry.Analysis.Spectral.DeTurckCoefficients
open DifferentialGeometry.Analysis.Spectral.MetricRealization

variable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private lemma one_le_one_add_sq {A : ℝ} (hA : 0 ≤ A) :
    1 ≤ (1 + A) ^ 2 := by
  nlinarith

private lemma sq_le_one_add_sq {A : ℝ} (hA : 0 ≤ A) :
    A ^ 2 ≤ (1 + A) ^ 2 := by
  nlinarith

private local instance instCompleteSpaceE_linearTerms : CompleteSpace E :=
  FiniteDimensional.complete ℝ E

theorem RicciDeTurckLowOrder.vectorBundle_sq_bound (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    (RicciDeTurckLowOrder.vectorBundleAlongPath g).HasSquaredDifferenceBound := by
  obtain ⟨Cout, hCout, happOut⟩ := exists_covariantJetNormSq_two_operatorFieldComposition_le (I := I) (M := M) hDim g 2 4 2
  obtain ⟨Cin, hCin, happIn⟩ := exists_covariantJetNormSq_two_operatorFieldComposition_le (I := I) (M := M) hDim g 2 1 4
  obtain ⟨Cipp, hCipp, happIp⟩ := exists_covariantJetNormSq_two_operatorFieldComposition_le (I := I) (M := M) hDim g 2 3 1
  obtain ⟨Cw, hCw, happW⟩ := exists_covariantJetNormSq_two_operatorFieldComposition_le (I := I) (M := M) hDim g 0 3 1
  obtain ⟨ρ, hρ0, traceBounds⟩ := pureTrace_h2_bounds hDim g
  obtain ⟨Ct1, Bt1, hCt1, hBt1, ht1⟩ := traceBounds 1
  obtain ⟨Ct2, Bt2, hCt2, hBt2, ht2⟩ := traceBounds 2
  obtain ⟨B0m, B1m, hB0m, hB1m, hmcdp⟩ :=
    RicciDeTurckLowOrder.mcd_pair_h2 (I := I) (M := M) hDim g
      (δ₀ := (1 : ℝ) / 3) (by norm_num) (by norm_num)
  obtain ⟨Bm, hBm, hmcdb⟩ :=
    RicciDeTurckLowOrder.metric_connection_difference_coefficient_sobolev_two_bound (I := I) (M := M) hDim g
      (δ₀ := (1 : ℝ) / 3) (by norm_num) (by norm_num)
  obtain ⟨W0, W1, hW0, hW1, hwxip⟩ :=
    exists_metricLoweredConnectionDifference_covariantJetNormSq_two_sub_tame_bound (I := I) (M := M) hDim g
      (δ₀ := (1 : ℝ) / 3) (by norm_num) (by norm_num)
  obtain ⟨Bs, hBs, hwxib⟩ := exists_metricLoweredConnectionDifference_covariantJetNormSq_bound (I := I) (M := M) hDim g
  set fr : ℝ := (Module.finrank ℝ E : ℝ) with hfrdef
  have hfr : 0 ≤ fr := Nat.cast_nonneg _
  have hfr2 : (0 : ℝ) ≤ fr ^ 2 := sq_nonneg _
  set Jp : ℝ := covariantJetNormSq (I := I) (M := M) g 2 (ipLowCoeff (I := I) (M := M) g)
    with hJpdef
  have hJp : 0 ≤ Jp := covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g _
  let Cs : ℝ → ℝ := fun R => (Bs R) ^ 2
  let M5 : ℝ → ℝ := fun R => 2 * (B0m R + B1m R) ^ 2 + 2 * (B1m R) ^ 2
  let M5w : ℝ → ℝ := fun R => 2 * (W0 R + W1 R) ^ 2 + 2 * (W1 R) ^ 2
  let Wb : ℝ → ℝ := fun R => Cw * Bt1 ^ 2 * Cs R
  let Wm : ℝ → ℝ := fun R =>
    2 * (Cw * Ct1 ^ 2 * Cs R + Cw * Bt1 ^ 2 * M5w R)
  let Ib : ℝ → ℝ := fun R => Cipp * Jp * fr ^ 2 * Wb R
  let Im : ℝ → ℝ := fun R => Cipp * Jp * fr ^ 2 * Wm R
  let Vb : ℝ → ℝ := fun R => fr * (Bm R) ^ 2
  let Vd : ℝ → ℝ := fun R => fr * M5 R
  let Sin : ℝ → ℝ := fun R => Cin * Vb R * Ib R
  let Kv : ℝ → ℝ := fun R => Cin * Vd R * Ib R
  let Ki : ℝ → ℝ := fun R => Cin * Vb R * Im R
  let K1 : ℝ → ℝ := fun R => Cout * Ct2 ^ 2 * Sin R
  let K2 : ℝ → ℝ := fun R => Cout * Bt2 ^ 2 * (2 * (Kv R + Ki R))
  let Bh : ℝ → ℝ := fun R => 4 * (2 * (K1 R + K2 R))
  have hCs : ∀ R : ℝ, 0 ≤ R → 0 ≤ Cs R := fun R hR => sq_nonneg _
  have hM5 : ∀ R : ℝ, 0 ≤ R → 0 ≤ M5 R := fun R hR => by
    have h1 : (0 : ℝ) ≤ 2 * (B0m R + B1m R) ^ 2 := by positivity
    have h2 : (0 : ℝ) ≤ 2 * (B1m R) ^ 2 := by positivity
    simp only [M5]
    exact add_nonneg h1 h2
  have hM5w : ∀ R : ℝ, 0 ≤ R → 0 ≤ M5w R := fun R hR => by
    have h1 : (0 : ℝ) ≤ 2 * (W0 R + W1 R) ^ 2 := by positivity
    have h2 : (0 : ℝ) ≤ 2 * (W1 R) ^ 2 := by positivity
    simp only [M5w]
    exact add_nonneg h1 h2
  have hWb : ∀ R : ℝ, 0 ≤ R → 0 ≤ Wb R := fun R hR =>
    mul_nonneg (mul_nonneg hCw (sq_nonneg _)) (hCs R hR)
  have hWm : ∀ R : ℝ, 0 ≤ R → 0 ≤ Wm R := fun R hR => by
    have h1 : (0 : ℝ) ≤ Cw * Ct1 ^ 2 * Cs R :=
      mul_nonneg (mul_nonneg hCw (sq_nonneg _)) (hCs R hR)
    have h2 : (0 : ℝ) ≤ Cw * Bt1 ^ 2 * M5w R :=
      mul_nonneg (mul_nonneg hCw (sq_nonneg _)) (hM5w R hR)
    simp only [Wm]
    exact mul_nonneg (by norm_num) (add_nonneg h1 h2)
  have hIb : ∀ R : ℝ, 0 ≤ R → 0 ≤ Ib R := fun R hR =>
    mul_nonneg (mul_nonneg (mul_nonneg hCipp hJp) hfr2) (hWb R hR)
  have hIm : ∀ R : ℝ, 0 ≤ R → 0 ≤ Im R := fun R hR =>
    mul_nonneg (mul_nonneg (mul_nonneg hCipp hJp) hfr2) (hWm R hR)
  have hVb : ∀ R : ℝ, 0 ≤ R → 0 ≤ Vb R := fun R hR =>
    mul_nonneg hfr (sq_nonneg _)
  have hVd : ∀ R : ℝ, 0 ≤ R → 0 ≤ Vd R := fun R hR =>
    mul_nonneg hfr (hM5 R hR)
  have hSin : ∀ R : ℝ, 0 ≤ R → 0 ≤ Sin R := fun R hR =>
    mul_nonneg (mul_nonneg hCin (hVb R hR)) (hIb R hR)
  have hKv : ∀ R : ℝ, 0 ≤ R → 0 ≤ Kv R := fun R hR =>
    mul_nonneg (mul_nonneg hCin (hVd R hR)) (hIb R hR)
  have hKi : ∀ R : ℝ, 0 ≤ R → 0 ≤ Ki R := fun R hR =>
    mul_nonneg (mul_nonneg hCin (hVb R hR)) (hIm R hR)
  have hK1 : ∀ R : ℝ, 0 ≤ R → 0 ≤ K1 R := fun R hR =>
    mul_nonneg (mul_nonneg hCout (sq_nonneg _)) (hSin R hR)
  have hK2 : ∀ R : ℝ, 0 ≤ R → 0 ≤ K2 R := fun R hR =>
    mul_nonneg (mul_nonneg hCout (sq_nonneg _))
      (mul_nonneg (by norm_num) (add_nonneg (hKv R hR) (hKi R hR)))
  have hBhnn : ∀ R : ℝ, 0 ≤ R → 0 ≤ Bh R := fun R hR => by
    simp only [Bh]
    exact mul_nonneg (by norm_num)
      (mul_nonneg (by norm_num) (add_nonneg (hK1 R hR) (hK2 R hR)))
  refine ⟨ρ, Bh, hρ0, hBhnn, ?_⟩
  intro T U hT hU δ hδ_le hδ0 hδT hδU hδZ
    R A D3 N hR hA hD3 hN hT2 hU2 hT3 hU3 hTU3
    hTn hUn hTUn s hs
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
  have hpl2u : 0 ≤ pl2 * u := mul_nonneg hpl20 hu0
  set mcdT : SmoothCcTensor g 0 3 :=
    metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g gmT g with hmT
  set mcdU : SmoothCcTensor g 0 3 :=
    metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g gmU g with hmU
  set cdT : SmoothCcTensor g 0 3 :=
    metricLoweredConnectionDifferenceCoefficient (I := I) g gmT with hcdT
  set cdU : SmoothCcTensor g 0 3 :=
    metricLoweredConnectionDifferenceCoefficient (I := I) g gmU with hcdU
  set Tr1T : SmoothCcTensor g 3 1 :=
    reindexedPureTrace g gmT 1 (Equiv.refl (Fin 3)) with hTr1T
  set Tr1U : SmoothCcTensor g 3 1 :=
    reindexedPureTrace g gmU 1 (Equiv.refl (Fin 3)) with hTr1U
  set WT : SmoothCcTensor g 0 1 :=
    deTurckVectorFieldCovector (I := I) (M := M) g gmT g with hWTdef
  set WU : SmoothCcTensor g 0 1 :=
    deTurckVectorFieldCovector (I := I) (M := M) g gmU g with hWUdef
  set IpT : SmoothCcTensor g 2 1 := ipLowCc (I := I) (M := M) g WT with hIpT
  set IpU : SmoothCcTensor g 2 1 := ipLowCc (I := I) (M := M) g WU with hIpU
  set VmT : SmoothCcTensor g 1 4 := lieCorrectionZeroVectorBundleMetricConnectionDifferenceTerm (I := I) (M := M) g gmT with hVmT
  set VmU : SmoothCcTensor g 1 4 := lieCorrectionZeroVectorBundleMetricConnectionDifferenceTerm (I := I) (M := M) g gmU with hVmU
  set LvT : SmoothCcTensor g 4 2 :=
    reindexedCometricDoubleTrace (I := I) (M := M) g gmT with hLvT
  set LvU : SmoothCcTensor g 4 2 :=
    reindexedCometricDoubleTrace (I := I) (M := M) g gmU with hLvU
  set InT : SmoothCcTensor g 2 4 :=
    ccOperatorFieldComp (I := I) (M := M) g 2 1 4 VmT IpT with hInT
  set InU : SmoothCcTensor g 2 4 :=
    ccOperatorFieldComp (I := I) (M := M) g 2 1 4 VmU IpU with hInU
  have hPQsq : ‖ccTensorToHs g 2 2 (P - Q)‖ ^ 2 ≤ u :=
    (pow_le_pow_left₀ (norm_nonneg _) hPQn 2).trans hNu
  obtain ⟨htp1', htb1'⟩ := ht1.pair_le P Q gmT gmU hPtie hQtie hPn hQn hPQsq
  obtain ⟨htp2', htb2'⟩ := ht2.pair_le P Q gmT gmU hPtie hQtie hPn hQn hPQsq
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
    refine (three_term_sq_le_weighted_product (b0 := B0m R) (b1 := B1m R) (a := A)
      (p := pl2) (u := u) (d := D3) hpl21 hplA2 hu0 hD3le).trans (le_of_eq ?_)
    simp only [M5]
  have hcdT2 : covariantJetNormSq (I := I) (M := M) g 2 cdT ≤ Cs R * pl2 := by
    rw [hcdT, ← metricLoweredConnectionDifference_eq_connectionDifferenceLoweredCc (I := I) (M := M) g gmT]
    refine (hwxib gmT P hPsymm hPtie hδ_le hδ0 hδP hδZ R A hR hA
      hP2 hP3).trans ?_
    have he : (Bs R * A) ^ 2 = (Bs R) ^ 2 * A ^ 2 := by ring
    rw [he]
    refine (mul_le_mul_of_nonneg_left hplA2 (sq_nonneg (Bs R))).trans
      (le_of_eq ?_)
    simp only [Cs]
  have hcdd2 : covariantJetNormSq (I := I) (M := M) g 2 (cdT - cdU) ≤
      M5w R * (pl2 * u) := by
    rw [hcdT, hcdU, ← metricLoweredConnectionDifference_eq_connectionDifferenceLoweredCc (I := I) (M := M) g gmT,
      ← metricLoweredConnectionDifference_eq_connectionDifferenceLoweredCc (I := I) (M := M) g gmU]
    refine (hwxip gmT gmU g P Q hPsymm hQsymm hPtie hQtie
      hδ_le hδ0 hδP hδ_le hδ0 hδQ R A D3 D3 hR hA hD3 hD3
      hQ2 hP3 hPQ2 hPQ3).trans ?_
    refine (three_term_sq_le_weighted_product (b0 := W0 R) (b1 := W1 R) (a := A)
      (p := pl2) (u := u) (d := D3) hpl21 hplA2 hu0 hD3le).trans (le_of_eq ?_)
    simp only [M5w]
  have hTr1T2 : covariantJetNormSq (I := I) (M := M) g 2 Tr1T ≤ Bt1 ^ 2 := by
    rw [hTr1T, covariantJetNormSq_reindexedPureTrace]
    exact htb1'.1
  have hTr1U2 : covariantJetNormSq (I := I) (M := M) g 2 Tr1U ≤ Bt1 ^ 2 := by
    rw [hTr1U, covariantJetNormSq_reindexedPureTrace]
    exact htb1'.2
  have hTr1d2 : covariantJetNormSq (I := I) (M := M) g 2 (Tr1T - Tr1U) ≤
      Ct1 ^ 2 * u := by
    rw [hTr1T, hTr1U, reindexedPureTrace_sub, covariantJetNormSq_reindexCoefficientInputSlots]
    exact htp1'
  have hWTform : WT = ccOperatorFieldComp (I := I) (M := M) g 0 3 1 Tr1T cdT := by
    rw [hWTdef, hTr1T, hcdT, deTurckVectorFieldCovector_eq_reindexedPureTrace_ccOperatorFieldComp]
  have hWUform : WU = ccOperatorFieldComp (I := I) (M := M) g 0 3 1 Tr1U cdU := by
    rw [hWUdef, hTr1U, hcdU, deTurckVectorFieldCovector_eq_reindexedPureTrace_ccOperatorFieldComp]
  have hWT2 : covariantJetNormSq (I := I) (M := M) g 2 WT ≤ Wb R * pl2 := by
    rw [hWTform]
    refine (happW Tr1T cdT).trans ?_
    calc
      Cw * covariantJetNormSq (I := I) (M := M) g 2 Tr1T *
          covariantJetNormSq (I := I) (M := M) g 2 cdT ≤
          Cw * Bt1 ^ 2 * (Cs R * pl2) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hTr1T2 hCw) hcdT2
          (covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g cdT)
          (mul_nonneg hCw (sq_nonneg _))
      _ = Wb R * pl2 := by
        simp only [Wb]
        ring
  have hWd2 : covariantJetNormSq (I := I) (M := M) g 2 (WT - WU) ≤ Wm R * (pl2 * u) := by
    rw [hWTform, hWUform]
    calc
      covariantJetNormSq (I := I) (M := M) g 2 (_ - _) ≤
          2 * (Cw * (Ct1 ^ 2 * u) * (Cs R * pl2) +
            Cw * Bt1 ^ 2 * (M5w R * (pl2 * u))) :=
        covariantJetNormSq_operatorFieldComposition_sub_le hCw hCw happW happW
          hTr1d2 hcdT2 hTr1U2 hcdd2
      _ = Wm R * (pl2 * u) := by
        simp only [Wm]
        ring
  have hIpT2 : covariantJetNormSq (I := I) (M := M) g 2 IpT ≤ Ib R * pl2 := by
    rw [hIpT, ipLowCc_eq_ccOperatorFieldComp]
    refine (happIp (ipLowCoeff (I := I) (M := M) g) _).trans ?_
    have hslot : covariantJetNormSq (I := I) (M := M) g 2
        (slotExtend (I := I) (M := M) g 1 2
          (slotExtend (I := I) (M := M) g 0 1 WT)) ≤
        fr * (fr * covariantJetNormSq (I := I) (M := M) g 2 WT) :=
      le_trans (covariantJetNormSq_slotExtend_le (I := I) (M := M) g 1 2 _)
        (mul_le_mul_of_nonneg_left (covariantJetNormSq_slotExtend_le (I := I) (M := M) g 0 1 _) hfr)
    calc
      Cipp * covariantJetNormSq (I := I) (M := M) g 2 (ipLowCoeff (I := I) (M := M) g) *
          covariantJetNormSq (I := I) (M := M) g 2
            (slotExtend (I := I) (M := M) g 1 2
              (slotExtend (I := I) (M := M) g 0 1 WT)) ≤
          Cipp * Jp * (fr * (fr * (Wb R * pl2))) := by
        refine mul_le_mul (le_of_eq (by rw [hJpdef]))
          (le_trans hslot
            (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hWT2 hfr) hfr))
          (covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g _)
          (mul_nonneg hCipp hJp)
      _ = Ib R * pl2 := by
        simp only [Ib]
        ring
  have hIpd2 : covariantJetNormSq (I := I) (M := M) g 2 (IpT - IpU) ≤
      Im R * (pl2 * u) := by
    rw [hIpT, hIpU, ← ipLowCc_sub, ipLowCc_eq_ccOperatorFieldComp]
    refine (happIp (ipLowCoeff (I := I) (M := M) g) _).trans ?_
    have hslot : covariantJetNormSq (I := I) (M := M) g 2
        (slotExtend (I := I) (M := M) g 1 2
          (slotExtend (I := I) (M := M) g 0 1 (WT - WU))) ≤
        fr * (fr * covariantJetNormSq (I := I) (M := M) g 2 (WT - WU)) :=
      le_trans (covariantJetNormSq_slotExtend_le (I := I) (M := M) g 1 2 _)
        (mul_le_mul_of_nonneg_left (covariantJetNormSq_slotExtend_le (I := I) (M := M) g 0 1 _) hfr)
    calc
      Cipp * covariantJetNormSq (I := I) (M := M) g 2 (ipLowCoeff (I := I) (M := M) g) *
          covariantJetNormSq (I := I) (M := M) g 2
            (slotExtend (I := I) (M := M) g 1 2
              (slotExtend (I := I) (M := M) g 0 1 (WT - WU))) ≤
          Cipp * Jp * (fr * (fr * (Wm R * (pl2 * u)))) := by
        refine mul_le_mul (le_of_eq (by rw [hJpdef]))
          (le_trans hslot
            (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hWd2 hfr) hfr))
          (covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g _)
          (mul_nonneg hCipp hJp)
      _ = Im R * (pl2 * u) := by
        simp only [Im]
        ring
  have hVmT2 : covariantJetNormSq (I := I) (M := M) g 2 VmT ≤ Vb R * pl2 := by
    rw [hVmT]
    refine (covariantJetNormSq_lieCorrectionZeroVectorBundleMetricConnectionDifferenceTerm_le (I := I) (M := M) g gmT).trans ?_
    calc
      fr * covariantJetNormSq (I := I) (M := M) g 2
          (metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g gmT g) ≤
          fr * ((Bm R) ^ 2 * pl2) := by
        have h := hmbT
        rw [hmT] at h
        exact mul_le_mul_of_nonneg_left h hfr
      _ = Vb R * pl2 := by
        simp only [Vb]
        ring
  have hVmU2 : covariantJetNormSq (I := I) (M := M) g 2 VmU ≤ Vb R * pl2 := by
    rw [hVmU]
    refine (covariantJetNormSq_lieCorrectionZeroVectorBundleMetricConnectionDifferenceTerm_le (I := I) (M := M) g gmU).trans ?_
    calc
      fr * covariantJetNormSq (I := I) (M := M) g 2
          (metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g gmU g) ≤
          fr * ((Bm R) ^ 2 * pl2) := by
        have h := hmbU
        rw [hmU] at h
        exact mul_le_mul_of_nonneg_left h hfr
      _ = Vb R * pl2 := by
        simp only [Vb]
        ring
  have hVmd2 : covariantJetNormSq (I := I) (M := M) g 2 (VmT - VmU) ≤
      Vd R * (pl2 * u) := by
    rw [hVmT, hVmU]
    refine (covariantJetNormSq_lieCorrectionZeroVectorBundleMetricConnectionDifferenceTerm_sub_le (I := I) (M := M) g gmT gmU).trans ?_
    calc
      fr * covariantJetNormSq (I := I) (M := M) g 2
          (metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g gmT g -
            metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g gmU g) ≤
          fr * (M5 R * (pl2 * u)) := by
        have h := hmpd
        rw [hmT, hmU] at h
        exact mul_le_mul_of_nonneg_left h hfr
      _ = Vd R * (pl2 * u) := by
        simp only [Vd]
        ring
  have hInT2 : covariantJetNormSq (I := I) (M := M) g 2 InT ≤ Sin R * (pl2 * pl2) := by
    rw [hInT]
    refine (happIn VmT IpT).trans ?_
    calc
      Cin * covariantJetNormSq (I := I) (M := M) g 2 VmT *
          covariantJetNormSq (I := I) (M := M) g 2 IpT ≤
          Cin * (Vb R * pl2) * (Ib R * pl2) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hVmT2 hCin) hIpT2
          (covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g IpT)
          (mul_nonneg hCin (mul_nonneg (hVb R hR) hpl20))
      _ = Sin R * (pl2 * pl2) := by
        simp only [Sin]
        ring
  have hInd2 : covariantJetNormSq (I := I) (M := M) g 2 (InT - InU) ≤
      2 * (Kv R * ((pl2 * pl2) * u) + Ki R * ((pl2 * pl2) * u)) := by
    rw [hInT, hInU]
    calc
      covariantJetNormSq (I := I) (M := M) g 2 (_ - _) ≤
          2 * (Cin * (Vd R * (pl2 * u)) * (Ib R * pl2) +
            Cin * (Vb R * pl2) * (Im R * (pl2 * u))) :=
        covariantJetNormSq_operatorFieldComposition_sub_le hCin hCin happIn happIn
          hVmd2 hIpT2 hVmU2 hIpd2
      _ = 2 * (Kv R * ((pl2 * pl2) * u) +
          Ki R * ((pl2 * pl2) * u)) := by
        simp only [Kv, Ki]
        ring
  have hLvd2 : covariantJetNormSq (I := I) (M := M) g 2 (LvT - LvU) ≤ Ct2 ^ 2 * u := by
    rw [hLvT, hLvU, reindexedCometricDoubleTrace_eq_pureTrace, reindexedCometricDoubleTrace_eq_pureTrace]
    exact htp2'
  have hLvU2 : covariantJetNormSq (I := I) (M := M) g 2 LvU ≤ Bt2 ^ 2 := by
    rw [hLvU, reindexedCometricDoubleTrace_eq_pureTrace]
    exact htb2'.2
  have hFormT : lieCorrectionZeroVectorBundle (I := I) (M := M) g gmT =
      (2 : ℝ) • ccOperatorFieldComp (I := I) (M := M) g 2 4 2 LvT InT := by
    rw [hLvT, hInT, hVmT, hIpT, hWTdef, lieCorrectionZeroVectorBundle_eq_expansion, lieCorrectionZeroVectorBundleExpansion]
  have hFormU : lieCorrectionZeroVectorBundle (I := I) (M := M) g gmU =
      (2 : ℝ) • ccOperatorFieldComp (I := I) (M := M) g 2 4 2 LvU InU := by
    rw [hLvU, hInU, hVmU, hIpU, hWUdef, lieCorrectionZeroVectorBundle_eq_expansion, lieCorrectionZeroVectorBundleExpansion]
  have hwhole : covariantJetNormSq (I := I) (M := M) g 2
      (lieCorrectionZeroVectorBundle (I := I) (M := M) g gmT - lieCorrectionZeroVectorBundle (I := I) (M := M) g gmU) ≤
      Bh R * ((pl2 * pl2) * u) := by
    rw [hFormT, hFormU, ← smul_sub, covariantJetNormSq_smul]
    have h4 : ((2 : ℝ)) ^ 2 = 4 := by norm_num
    rw [h4]
    calc
      (4 : ℝ) * covariantJetNormSq (I := I) (M := M) g 2 (_ - _) ≤
          4 * (2 * (Cout * (Ct2 ^ 2 * u) * (Sin R * (pl2 * pl2)) +
            Cout * Bt2 ^ 2 * (2 * (Kv R * ((pl2 * pl2) * u) +
              Ki R * ((pl2 * pl2) * u))))) :=
        mul_le_mul_of_nonneg_left
          (covariantJetNormSq_operatorFieldComposition_sub_le hCout hCout happOut happOut
          hLvd2 hInT2 hLvU2 hInd2)
          (by norm_num)
      _ = Bh R * ((pl2 * pl2) * u) := by
        simp only [Bh, K1, K2]
        ring
  exact hwhole

theorem RicciDeTurckLowOrder.exists_lieCorrectionZeroVectorBundle_covariantJetNormSq_difference_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    (RicciDeTurckLowOrder.vectorBundleAlongPath g).HasThirdOrderDifferenceBound :=
  (RicciDeTurckLowOrder.vectorBundle_sq_bound hDim g).thirdOrder

theorem exists_lieCorrectionZeroVectorBundle_covariantJetNormSq_difference_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    (RicciDeTurckLowOrder.vectorBundleAlongPath g).HasTameDifferenceBound :=
  (RicciDeTurckLowOrder.vectorBundle_sq_bound hDim g).tame

end DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

end
end

section

noncomputable section

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal BigOperators

open DifferentialGeometry.Analysis.Spectral (reindexedPureTrace)
namespace DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

open DifferentialGeometry.Integral.Connection
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Sobolev
  (iteratedCovGrad iteratedCovGrad_succ iteratedCovGrad_zero metricConnectionDifferenceLoweredCoefficient
   rsDomDomCongrSection rsDomDomCongrSection_toSection)
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert
open DifferentialGeometry.Analysis.Spectral
  (operatorFieldApply operatorFieldApplication_add_left operatorFieldApplication_add_right operatorFieldApplication_assoc operatorFieldApplication_smul_left operatorFieldApplication_smul_right operatorFieldApplication_sub_left operatorFieldApplication_toSection ccOperatorFieldComp
   operatorFieldComposition_toSection operatorFieldComposition_zero_eq_operatorFieldApply ccInputSlotSymm ccInputSlotSymm ccOperatorFieldComp
   ccSlotSwapField ccSlotSwapField_toSection deTurckLieTopOrderPairingFamily lieCorrectionZeroMixedConnection lieCorrectionZeroRiemann lieCorrectionZeroVectorBundle
   lieCorrectionZeroField operatorFieldApply permCoeff tensorRSDomDomCongr slotExtend slotSwapFib slotSwapFib_apply
   slotExtendFib_apply slotExtend_toSection slotExtendIter ccTensor02Symm_eq_self
   tail_base_split toModel_rsDomDomCongr_apply)
open DifferentialGeometry.Geometry.Connection (slotInsertEndoCc slotInsertEndoCc_toSection)
open DifferentialGeometry.Tensor0SBundle (slotInsertEndomorphism_apply_eval)
open DifferentialGeometry.PDE.DeTurck.RicciLinearization
open DifferentialGeometry.Analysis.Spectral.DeTurck
open DifferentialGeometry.Analysis.Spectral.MetricRealization

namespace LieCorrectionZeroFiberOperators

private abbrev lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne :=
  DifferentialGeometry.Analysis.Spectral.LieCorrectionZeroFiberOperators.lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne

private abbrev lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoThreeOne :=
  DifferentialGeometry.Analysis.Spectral.LieCorrectionZeroFiberOperators.lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoThreeOne

private abbrev lieCorrectionZeroMixedConnectionPermutationCycleZeroOneFour :=
  DifferentialGeometry.Analysis.Spectral.LieCorrectionZeroFiberOperators.lieCorrectionZeroMixedConnectionPermutationCycleZeroOneFour

end LieCorrectionZeroFiberOperators

variable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

namespace RicciDeTurckPairing

omit [SigmaCompactSpace M] in
omit [BoundarylessManifold I M] in
theorem ricciCovariantDerivativeConnectionDifference_self
    (g gm : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2) :
    operatorFieldApply (I := I) (M := M) g 2 2
        (RicciDeTurckLowOrder.ricciCovariantDerivativeConnectionDifferenceLowOrder (I := I) (M := M) g gm T) T =
      operatorFieldApply (I := I) (M := M) g 3 2
        (RicciDeTurckLowOrder.ricciConnectionDerivativeTransposedCoefficient (I := I) (M := M) g gm T)
        (iteratedCovGrad (I := I) g 0 2 1 T) := by
  rw [iteratedCovGrad_succ, iteratedCovGrad_zero]
  exact RicciDeTurckLowOrder.ricciCovariantDerivativeConnectionDifferenceLowOrder_apply (I := I) (M := M) g gm T T

omit [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
theorem operatorFieldApplication_ipLowCc_eq_cometricRaiseSlot0Field
    (g : SmoothRiemannianMetric I M) (om : SmoothCcTensor g 0 1)
    (W : SmoothCcTensor g 0 2) :
    operatorFieldApply (I := I) (M := M) g 2 1
        (ipLowCc (I := I) (M := M) g om) W =
      operatorFieldApply (I := I) (M := M) g 1 1
        (cometricRaiseSlot0Field (I := I) (M := M) g 0 W) om := by
  apply smoothCcTensor_ext_of_unitModel (I := I) (M := M) g
  intro x
  let alpha : Tensor0SSpace 1 I x :=
    (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 1 I x from om.toSection x)
      (unitTensor (I := I) (M := M) x)
  have hflat : ∀ z : TangentSpace I x,
      unitModel (I := I) (M := M) g 1 om x (fun _ : Fin 1 => z) =
        g.inner x (inverseMetricSharpFib (I := I) g x alpha) z := by
    intro z
    rw [inverseMetricSharpFib_inner]
    change Tensor0SSpace.toModel alpha (fun _ : Fin 1 => (z : E)) =
      cotangentToDualLinear (I := I) (x := x) alpha z
    rw [show cotangentToDualLinear (I := I) (x := x) alpha z =
      cotangentToDual (I := I) (x := x) alpha z from rfl]
    rw [cotangentToDual_apply]
    rfl
  apply ContinuousMultilinearMap.ext
  intro m
  rw [unitModel, unitModel, operatorFieldApplication_toSection, operatorFieldApplication_toSection,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  rw [ipLowCc_toSec_ip (I := I) (M := M) g om x
    (inverseMetricSharpFib (I := I) g x alpha) hflat]
  rw [cometricRaiseSlot0Field_toSection,
    cometricRaiseSlot0Fib_clm_apply]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
theorem operatorFieldComposition_slotExtend_apply
    (g : SmoothRiemannianMetric I M) (a b c : ℕ)
    (A : SmoothCcTensor g b c) (B : SmoothCcTensor g a b) :
    ccOperatorFieldComp (I := I) (M := M) g (a + 1) (b + 1) (c + 1)
        (slotExtend (I := I) (M := M) g b c A)
        (slotExtend (I := I) (M := M) g a b B) =
      slotExtend (I := I) (M := M) g a c
        (ccOperatorFieldComp (I := I) (M := M) g a b c A B) := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  rw [operatorFieldComposition_toSection, slotExtend_toSection, slotExtend_toSection,
    slotExtend_toSection, operatorFieldComposition_toSection]
  apply ContinuousLinearMap.ext
  intro D
  rw [ContinuousLinearMap.comp_apply]
  rw [DifferentialGeometry.Analysis.Spectral.slotExtendFib_apply,
    DifferentialGeometry.Analysis.Spectral.slotExtendFib_apply,
    DifferentialGeometry.Analysis.Spectral.slotExtendFib_apply]
  rw [ContinuousLinearEquiv.apply_symm_apply]
  rw [ContinuousLinearMap.comp_assoc]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
theorem operatorFieldComposition_slotExtendIter_two_apply
    (g : SmoothRiemannianMetric I M) (a b c : ℕ)
    (A : SmoothCcTensor g b c) (B : SmoothCcTensor g a b) :
    ccOperatorFieldComp (I := I) (M := M) g (a + 2) (b + 2) (c + 2)
        (slotExtendIter (I := I) (M := M) g b c 2 A)
        (slotExtendIter (I := I) (M := M) g a b 2 B) =
      slotExtendIter (I := I) (M := M) g a c 2
        (ccOperatorFieldComp (I := I) (M := M) g a b c A B) := by
  change ccOperatorFieldComp (I := I) (M := M) g ((a + 1) + 1) ((b + 1) + 1) ((c + 1) + 1)
      (slotExtend (I := I) (M := M) g (b + 1) (c + 1)
        (slotExtend (I := I) (M := M) g b c A))
      (slotExtend (I := I) (M := M) g (a + 1) (b + 1)
        (slotExtend (I := I) (M := M) g a b B)) =
    slotExtend (I := I) (M := M) g (a + 1) (c + 1)
      (slotExtend (I := I) (M := M) g a c
        (ccOperatorFieldComp (I := I) (M := M) g a b c A B))
  rw [operatorFieldComposition_slotExtend_apply (I := I) (M := M) g (a + 1) (b + 1) (c + 1)]
  rw [operatorFieldComposition_slotExtend_apply (I := I) (M := M) g a b c]

def tensorThreeTwoBlockPermutation : Equiv.Perm (Fin 5) :=
  ⟨![2, 3, 4, 0, 1], ![3, 4, 0, 1, 2], by decide, by decide⟩

noncomputable def tensorThreeTwoProductCoefficient
    (g : SmoothRiemannianMetric I M) (W : SmoothCcTensor g 0 2) :
    SmoothCcTensor g 3 5 :=
  ccOperatorFieldComp (I := I) (M := M) g 3 5 5
    (permCoeff (I := I) (M := M) g tensorThreeTwoBlockPermutation)
    (slotExtendIter (I := I) (M := M) g 0 2 3 W)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
theorem tensorThreeTwoProductCoefficient_apply
    (g : SmoothRiemannianMetric I M) (K : SmoothCcTensor g 0 3)
    (W : SmoothCcTensor g 0 2) :
    ccOperatorFieldComp (I := I) (M := M) g 0 3 5
        (tensorThreeTwoProductCoefficient (I := I) (M := M) g W) K =
      ccOperatorFieldComp (I := I) (M := M) g 0 2 5
        (slotExtendIter (I := I) (M := M) g 0 3 2 K) W := by
  rw [operatorFieldComposition_zero_eq_operatorFieldApply,
    operatorFieldComposition_zero_eq_operatorFieldApply, tensorThreeTwoProductCoefficient,
    ← operatorFieldApplication_assoc, ← operatorFieldComposition_zero_eq_operatorFieldApply,
    operatorFieldComposition_permCoeff_zero]
  apply smoothCcTensor_ext_of_unitModel (I := I) (M := M) g
  intro x
  rw [domDomCongrSection_unitModel]
  apply ContinuousMultilinearMap.ext
  intro m
  rw [ContinuousMultilinearMap.domDomCongr_apply]
  rw [unitModel, unitModel, operatorFieldApplication_toSection, operatorFieldApplication_toSection,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  rw [DifferentialGeometry.Analysis.Spectral.slotExtendIter_zero_eval g 3 2 W, DifferentialGeometry.Analysis.Spectral.slotExtendIter_zero_eval g 2 3 K, mul_comm]
  congr 2 <;> funext j <;> fin_cases j <;> rfl

noncomputable def lieCorrectionZeroMixedConnectionHalfDerivativeCoefficient
    (g gm gB : SmoothRiemannianMetric I M) (W : SmoothCcTensor g 0 2)
    (σlast : Equiv.Perm (Fin 4)) : SmoothCcTensor g 3 2 :=
  ccOperatorFieldComp (I := I) (M := M) g 3 4 2
    (reindexedPureTrace g gm 2 σlast)
    (ccOperatorFieldComp (I := I) (M := M) g 3 6 4
      (reindexedPureTrace g gm 4
        LieCorrectionZeroFiberOperators.lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoThreeOne)
      (ccOperatorFieldComp (I := I) (M := M) g 3 3 6
        (slotExtendIter (I := I) (M := M) g 0 3 3
          (metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g gm gB))
        (ccOperatorFieldComp (I := I) (M := M) g 3 5 3
          (reindexedPureTrace g gm 3
            LieCorrectionZeroFiberOperators.lieCorrectionZeroMixedConnectionPermutationCycleZeroOneFour)
          (ccOperatorFieldComp (I := I) (M := M) g 3 3 5
            (tensorThreeTwoProductCoefficient (I := I) (M := M) g W)
            (RicciDeTurckLowOrder.metricConnectionDifferenceLoweringCoefficient (I := I) (M := M) g)))))

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem lieCorrectionZeroMixedConnectionHalfDerivativeCoefficient_apply
    (g gm gB : SmoothRiemannianMetric I M) (P W : SmoothCcTensor g 0 2)
    (σlast : Equiv.Perm (Fin 4))
    (hP : ∀ (x : M) (u v : TangentSpace I x),
      ccTensorBilin (I := I) g P x u v =
        ccTensorBilin (I := I) g P x v u)
    (htie : ∀ (x : M) (u v : TangentSpace I x),
      gm.inner x u v =
        g.inner x u v + ccTensorBilinSymm (I := I) g P x u v) :
    operatorFieldApply (I := I) (M := M) g 2 2
        (lieCorrectionZeroMixedConnectionHalfExpansion (I := I) (M := M) g gm gB σlast) W =
      operatorFieldApply (I := I) (M := M) g 3 2
        (lieCorrectionZeroMixedConnectionHalfDerivativeCoefficient (I := I) (M := M) g gm gB W σlast)
        (covGrad (I := I) (M := M) g 0 2 P) := by
  have hprod :
      operatorFieldApply (I := I) (M := M) g 2 5
          (slotExtendIter (I := I) (M := M) g 0 3 2
            (metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g gm g)) W =
        operatorFieldApply (I := I) (M := M) g 3 5
          (tensorThreeTwoProductCoefficient (I := I) (M := M) g W)
          (metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g gm g) := by
    simpa only [operatorFieldComposition_zero_eq_operatorFieldApply] using
      (tensorThreeTwoProductCoefficient_apply (I := I) (M := M) g
        (metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g gm g) W).symm
  have hconn :
      operatorFieldApply (I := I) (M := M) g 3 3
          (RicciDeTurckLowOrder.metricConnectionDifferenceLoweringCoefficient (I := I) (M := M) g)
          (covGrad (I := I) (M := M) g 0 2 P) =
        metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g gm g := by
    simpa only [operatorFieldComposition_zero_eq_operatorFieldApply] using
      RicciDeTurckLowOrder.metricConnectionDifferenceLoweringCoefficient_apply (I := I) (M := M) g gm P hP htie
  rw [lieCorrectionZeroMixedConnectionHalfExpansion]
  conv_lhs =>
    rw [← operatorFieldApplication_assoc, ← operatorFieldApplication_assoc, ← operatorFieldApplication_assoc, ← operatorFieldApplication_assoc]
  rw [hprod, ← hconn]
  rw [lieCorrectionZeroMixedConnectionHalfDerivativeCoefficient]
  conv_rhs =>
    rw [← operatorFieldApplication_assoc, ← operatorFieldApplication_assoc, ← operatorFieldApplication_assoc, ← operatorFieldApplication_assoc,
      ← operatorFieldApplication_assoc]

noncomputable def lieCorrectionZeroMixedConnectionDerivativeCoefficient
    (g gm gB : SmoothRiemannianMetric I M) (W : SmoothCcTensor g 0 2) :
    SmoothCcTensor g 3 2 :=
  (2 : ℝ) •
    (lieCorrectionZeroMixedConnectionHalfDerivativeCoefficient (I := I) (M := M) g gm gB W
        LieCorrectionZeroFiberOperators.lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne +
      lieCorrectionZeroMixedConnectionHalfDerivativeCoefficient (I := I) (M := M) g gm gB W
        (lieCorrectionZeroMixedConnectionTraceOutputSwapPermutation * LieCorrectionZeroFiberOperators.lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne))

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem lieCorrectionZeroMixedConnectionDerivativeCoefficient_apply
    (g gm gB : SmoothRiemannianMetric I M) (P W : SmoothCcTensor g 0 2)
    (hP : ∀ (x : M) (u v : TangentSpace I x),
      ccTensorBilin (I := I) g P x u v =
        ccTensorBilin (I := I) g P x v u)
    (htie : ∀ (x : M) (u v : TangentSpace I x),
      gm.inner x u v =
        g.inner x u v + ccTensorBilinSymm (I := I) g P x u v) :
    operatorFieldApply (I := I) (M := M) g 2 2
        (lieCorrectionZeroMixedConnectionExpansion (I := I) (M := M) g gm gB) W =
      operatorFieldApply (I := I) (M := M) g 3 2
        (lieCorrectionZeroMixedConnectionDerivativeCoefficient (I := I) (M := M) g gm gB W)
        (covGrad (I := I) (M := M) g 0 2 P) := by
  rw [lieCorrectionZeroMixedConnectionExpansion, operatorFieldApplication_smul_left, operatorFieldApplication_add_left]
  have hhalf := lieCorrectionZeroMixedConnectionHalfDerivativeCoefficient_apply (I := I) (M := M) g gm gB P W
    LieCorrectionZeroFiberOperators.lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne hP htie
  have hhalf' := lieCorrectionZeroMixedConnectionHalfDerivativeCoefficient_apply (I := I) (M := M) g gm gB P W
    (lieCorrectionZeroMixedConnectionTraceOutputSwapPermutation * LieCorrectionZeroFiberOperators.lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne) hP htie
  rw [hhalf, hhalf']
  rw [lieCorrectionZeroMixedConnectionDerivativeCoefficient, operatorFieldApplication_smul_left, operatorFieldApplication_add_left]

noncomputable def lieCorrectionZeroVectorBundleUnscaledDerivativeCoefficient
    (g gm : SmoothRiemannianMetric I M) (W : SmoothCcTensor g 0 2) :
    SmoothCcTensor g 3 2 :=
  ccOperatorFieldComp (I := I) (M := M) g 3 4 2
    (reindexedCometricDoubleTrace (I := I) (M := M) g gm)
    (ccOperatorFieldComp (I := I) (M := M) g 3 1 4
      (lieCorrectionZeroVectorBundleMetricConnectionDifferenceTerm (I := I) (M := M) g gm)
      (ccOperatorFieldComp (I := I) (M := M) g 3 1 1
        (cometricRaiseSlot0Field (I := I) (M := M) g 0 W)
        (ccOperatorFieldComp (I := I) (M := M) g 3 3 1
          (reindexedPureTrace g gm 1 (Equiv.refl _))
          (RicciDeTurckLowOrder.connectionDifferenceLowOrderOperator (I := I) (M := M) g gm))))

noncomputable def lieCorrectionZeroVectorBundleDerivativeCoefficient
    (g gm : SmoothRiemannianMetric I M) (W : SmoothCcTensor g 0 2) :
    SmoothCcTensor g 3 2 :=
  (2 : ℝ) • lieCorrectionZeroVectorBundleUnscaledDerivativeCoefficient (I := I) (M := M) g gm W

omit [SigmaCompactSpace M] in
theorem lieCorrectionZeroVectorBundleDerivativeCoefficient_apply
    (g gm : SmoothRiemannianMetric I M) (P W : SmoothCcTensor g 0 2)
    (hP : ∀ (x : M) (u v : TangentSpace I x),
      ccTensorBilin (I := I) g P x u v =
        ccTensorBilin (I := I) g P x v u)
    (htie : ∀ (x : M) (u v : TangentSpace I x),
      gm.inner x u v =
        g.inner x u v + ccTensorBilinSymm (I := I) g P x u v) :
    operatorFieldApply (I := I) (M := M) g 2 2
        (lieCorrectionZeroVectorBundleExpansion (I := I) (M := M) g gm) W =
      operatorFieldApply (I := I) (M := M) g 3 2
        (lieCorrectionZeroVectorBundleDerivativeCoefficient (I := I) (M := M) g gm W)
        (covGrad (I := I) (M := M) g 0 2 P) := by
  have hip := operatorFieldApplication_ipLowCc_eq_cometricRaiseSlot0Field (I := I) (M := M) g (deTurckVectorFieldCovector (I := I) (M := M) g gm g) W
  have hw := deTurckVectorFieldCovector_eq_reindexedPureTrace_ccOperatorFieldComp (I := I) (M := M) g gm
  have hconn := RicciDeTurckLowOrder.connectionDifferenceLowOrderOperator_apply (I := I) (M := M) g gm P hP htie
  rw [lieCorrectionZeroVectorBundleExpansion, operatorFieldApplication_smul_left]
  rw [← operatorFieldApplication_assoc, ← operatorFieldApplication_assoc]
  rw [hip]
  rw [hw, operatorFieldComposition_zero_eq_operatorFieldApply]
  rw [← hconn]
  rw [operatorFieldComposition_zero_eq_operatorFieldApply]
  rw [lieCorrectionZeroVectorBundleDerivativeCoefficient, lieCorrectionZeroVectorBundleUnscaledDerivativeCoefficient, operatorFieldApplication_smul_left]
  conv_rhs =>
    rw [← operatorFieldApplication_assoc, ← operatorFieldApplication_assoc, ← operatorFieldApplication_assoc, ← operatorFieldApplication_assoc]

noncomputable def connectionDifferenceInsertionInnerDerivativeCoefficient
    (g : SmoothRiemannianMetric I M) (W : SmoothCcTensor g 0 2) :
    SmoothCcTensor g 3 3 :=
  ccOperatorFieldComp (I := I) (M := M) g 3 3 3
    (slotInsertEndoCc (I := I) (M := M) g 2
      (symmRaiseEndo (I := I) (M := M) g W))
    (permCoeff (I := I) (M := M) g (finRotate 3))

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma unitModel_eq_ccTensorBilin_toModel
    (g : SmoothRiemannianMetric I M) (S : SmoothCcTensor g 0 2)
    (x : M) (v : Fin 2 → E) :
    unitModel (I := I) (M := M) g 2 S x v =
      ccTensorBilin (I := I) g S x
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 0))
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 1)) := by
  have h := unitModel_eq_ccTensorBilin (I := I) (M := M) g S x
    ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 0))
    ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 1))
  change unitModel (I := I) (M := M) g 2 S x
      ![tangentSpaceModelContinuousLinearEquiv (I := I) x
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 0)),
        tangentSpaceModelContinuousLinearEquiv (I := I) x
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 1))] = _ at h
  have hv : v = ![v 0, v 1] := by
    funext i
    fin_cases i <;> rfl
  conv_lhs => rw [hv]
  simpa only [ContinuousLinearEquiv.apply_symm_apply] using h

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] in
private lemma connContr11_insert_toModel
    (g₁ g₀ : SmoothRiemannianMetric I M) (x : M)
    (D : Tensor0SSpace 2 I x) (v : Fin 3 → E) :
    Tensor0SSpace.toModel
        ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 3 I x from
          (connectionDifferenceContrInsertionInnerField (I := I) g₀ g₁).toSection x) D) v =
      Tensor0SSpace.toModel D
        ![tangentSpaceModelContinuousLinearEquiv (I := I) x
            (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x
              ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 1))
              ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 2))),
          v 0] := by
  rw [connectionDifferenceContrInsertionInnerField_toSection, connContr11_insert]
  congr 1

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] in
private lemma metricLoweredConnectionDifferenceCoefficient_unitModel_toModel
    (g g₁ : SmoothRiemannianMetric I M) (x : M) (v : Fin 3 → E) :
    unitModel (I := I) (M := M) g 3
        (metricLoweredConnectionDifferenceCoefficient (I := I) g g₁) x v =
      g.inner x (PDE.DeTurck.connectionDifference (I := I) g₁ g x
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 0))
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 1)))
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 2)) := by
  have h :=
    DifferentialGeometry.Analysis.Parabolic.TensorSpectral.connectionDifferenceLoweredCc_unitModel_apply_tangent
      (I := I) (M := M) g g₁ x
    (fun i => (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v i))
  simpa only [ContinuousLinearEquiv.apply_symm_apply] using h

omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] [SigmaCompactSpace M] in
theorem connectionDifferenceInsertionInnerDerivativeCoefficient_apply
    (g gm : SmoothRiemannianMetric I M) (W : SmoothCcTensor g 0 2) :
    operatorFieldApply (I := I) (M := M) g 2 3
        (connectionDifferenceContrInsertionInnerField (I := I) g gm)
        (ccTensor02Symm (I := I) (M := M) g W) =
      operatorFieldApply (I := I) (M := M) g 3 3
        (connectionDifferenceInsertionInnerDerivativeCoefficient (I := I) (M := M) g W)
        (metricLoweredConnectionDifferenceCoefficient (I := I) g gm) := by
  rw [connectionDifferenceInsertionInnerDerivativeCoefficient, ← operatorFieldApplication_assoc]
  rw [show operatorFieldApply (I := I) (M := M) g 3 3
      (permCoeff (I := I) (M := M) g (finRotate 3))
      (metricLoweredConnectionDifferenceCoefficient (I := I) g gm) =
        domDomCongrSection (I := I) g (finRotate 3)
          (metricLoweredConnectionDifferenceCoefficient (I := I) g gm) by
    simpa only [operatorFieldComposition_zero_eq_operatorFieldApply] using
      operatorFieldComposition_permCoeff_zero (I := I) (M := M) g (finRotate 3)
        (metricLoweredConnectionDifferenceCoefficient (I := I) g gm)]
  apply smoothCcTensor_ext_of_unitModel (I := I) (M := M) g
  intro x
  apply ContinuousMultilinearMap.ext
  intro m
  rw [unitModel, unitModel, operatorFieldApplication_toSection, operatorFieldApplication_toSection,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  rw [connContr11_insert_toModel]
  change unitModel (I := I) (M := M) g 2 (ccTensor02Symm (I := I) (M := M) g W) x _ = _
  rw [unitModel_eq_ccTensorBilin_toModel]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
    ContinuousLinearEquiv.symm_apply_apply]
  rw [smoothCcTensorBilinForm_ccTensor02Symm]
  change _ = Tensor0SSpace.toModel
    (DifferentialGeometry.Tensor0SBundle.slotInsertEndomorphism (I := I) (M := M) 3 0 x
      (symmRaiseEndo (I := I) (M := M) g W x)
      ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 3 I x from
        (domDomCongrSection (I := I) g (finRotate 3)
          (metricLoweredConnectionDifferenceCoefficient (I := I) g gm)).toSection x)
        (unitTensor (I := I) (M := M) x))) m
  rw [slotInsertEndomorphism_apply_eval]
  change _ = unitModel (I := I) (M := M) g 3
    (domDomCongrSection (I := I) g (finRotate 3)
      (metricLoweredConnectionDifferenceCoefficient (I := I) g gm)) x
    (Function.update m 0
      (tangentLinearMapToModel (symmRaiseEndo (I := I) (M := M) g W x) (m 0)))
  rw [domDomCongrSection_unitModel, ContinuousMultilinearMap.domDomCongr_apply]
  rw [show (fun i =>
      Function.update m 0
        (tangentLinearMapToModel (symmRaiseEndo (I := I) (M := M) g W x) (m 0))
          ((finRotate 3) i)) =
        ![m 1, m 2,
          tangentLinearMapToModel (symmRaiseEndo (I := I) (M := M) g W x) (m 0)] by
    funext j
    fin_cases j <;> rfl]
  rw [metricLoweredConnectionDifferenceCoefficient_unitModel_toModel]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, tangentLinearMapToModel_apply,
    ContinuousLinearEquiv.symm_apply_apply]
  rw [g.symm, symmRaiseEndo_apply, inner_symmRaiseEndo]
  exact ccTensorBilinSymm_symm (I := I) g W x _ _

noncomputable def connectionDifferenceInsertionInnerActionCoefficient
    (g gm : SmoothRiemannianMetric I M) (W : SmoothCcTensor g 0 2) :
    SmoothCcTensor g 3 3 :=
  ccOperatorFieldComp (I := I) (M := M) g 3 3 3
    (connectionDifferenceInsertionInnerDerivativeCoefficient (I := I) (M := M) g W)
    (RicciDeTurckLowOrder.connectionDifferenceLowOrderOperator (I := I) (M := M) g gm)

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem connectionDifferenceInsertionInnerActionCoefficient_apply
    (g gm : SmoothRiemannianMetric I M) (P W : SmoothCcTensor g 0 2)
    (hP : ∀ (x : M) (u v : TangentSpace I x),
      ccTensorBilin (I := I) g P x u v =
        ccTensorBilin (I := I) g P x v u)
    (htie : ∀ (x : M) (u v : TangentSpace I x),
      gm.inner x u v =
        g.inner x u v + ccTensorBilinSymm (I := I) g P x u v) :
    operatorFieldApply (I := I) (M := M) g 2 3
        (connectionDifferenceContrInsertionInnerField (I := I) g gm)
        (ccTensor02Symm (I := I) (M := M) g W) =
      operatorFieldApply (I := I) (M := M) g 3 3
        (connectionDifferenceInsertionInnerActionCoefficient (I := I) (M := M) g gm W)
        (covGrad (I := I) (M := M) g 0 2 P) := by
  rw [connectionDifferenceInsertionInnerDerivativeCoefficient_apply (I := I) (M := M) g gm W]
  rw [← RicciDeTurckLowOrder.connectionDifferenceLowOrderOperator_apply (I := I) (M := M) g gm P hP htie]
  rw [connectionDifferenceInsertionInnerActionCoefficient, ← operatorFieldApplication_assoc]
  rw [operatorFieldComposition_zero_eq_operatorFieldApply]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
private theorem operatorFieldApplication_reindexCoefficientInputSlots_symmetrized_input
    (g : SmoothRiemannianMetric I M) {s : ℕ}
    (R : SmoothCcTensor g 2 s) (W : SmoothCcTensor g 0 2) :
    operatorFieldApply g 2 s
        (reindexCoefficientInputSlots g 2 s R perm210)
        (ccTensor02Symm g W) =
      operatorFieldApply g 2 s R
        (ccTensor02Symm g W) := by
  apply smoothCcTensor_ext_of_unitModel g
  refine unitModel_operatorFieldApply_reindexCoefficientInputSlots g 2 s R perm210 _ _ ?_
  intro x
  have hperm : perm210 = Equiv.swap (0 : Fin 2) 1 := by
    ext j
    fin_cases j <;> rfl
  rw [hperm, ccTensor02Symm, unitModel_smul, unitModel_add, domDomCongrSection_unitModel]
  apply ContinuousMultilinearMap.ext
  intro v
  simp only [smul_apply, add_apply, ContinuousMultilinearMap.domDomCongr_apply]
  rw [add_comm]
  congr 3
  funext j
  fin_cases j <;> rfl

noncomputable def ricciQuadraticKernelDerivativeNestedTerm
    (g gm : SmoothRiemannianMetric I M) (W : SmoothCcTensor g 0 2)
    (mid : Equiv.Perm (Fin 3)) (out : Equiv.Perm (Fin 4)) :
    SmoothCcTensor g 3 4 :=
  ricciQuadraticConnectionBlock g gm out
    (ccOperatorFieldComp g 3 3 3 (permCoeff g mid)
      (connectionDifferenceInsertionInnerActionCoefficient g gm W))

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem ricciQuadraticKernelDerivativeNestedTerm_apply
    (g gm : SmoothRiemannianMetric I M) (P W : SmoothCcTensor g 0 2)
    (mid : Equiv.Perm (Fin 3)) (out : Equiv.Perm (Fin 4))
    (hP : ∀ (x : M) (u v : TangentSpace I x),
      ccTensorBilin (I := I) g P x u v =
        ccTensorBilin (I := I) g P x v u)
    (htie : ∀ (x : M) (u v : TangentSpace I x),
      gm.inner x u v =
        g.inner x u v + ccTensorBilinSymm (I := I) g P x u v) :
    operatorFieldApply (I := I) (M := M) g 2 4
        (ricciQuadraticConnectionBlock g gm out (ricciQuadraticConnectionInner g gm mid))
        (ccTensor02Symm (I := I) (M := M) g W) =
      operatorFieldApply (I := I) (M := M) g 3 4
        (ricciQuadraticKernelDerivativeNestedTerm (I := I) (M := M) g gm W mid out)
        (covGrad (I := I) (M := M) g 0 2 P) := by
  simp only [ricciQuadraticKernelDerivativeNestedTerm, ricciQuadraticConnectionBlock,
    ricciQuadraticConnectionInner, ← operatorFieldApplication_assoc,
    connectionDifferenceInsertionInnerActionCoefficient_apply g gm P W hP htie]

noncomputable def ricciQuadraticKernelDerivativeDirectTerm
    (g gm : SmoothRiemannianMetric I M) (W : SmoothCcTensor g 0 2)
    (out : Equiv.Perm (Fin 4)) : SmoothCcTensor g 3 4 :=
  ricciQuadraticConnectionBlock g gm out
    (connectionDifferenceInsertionInnerActionCoefficient g gm W)

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem ricciQuadraticKernelDerivativeDirectTerm_apply
    (g gm : SmoothRiemannianMetric I M) (P W : SmoothCcTensor g 0 2)
    (out : Equiv.Perm (Fin 4))
    (hP : ∀ (x : M) (u v : TangentSpace I x),
      ccTensorBilin (I := I) g P x u v =
        ccTensorBilin (I := I) g P x v u)
    (htie : ∀ (x : M) (u v : TangentSpace I x),
      gm.inner x u v =
        g.inner x u v + ccTensorBilinSymm (I := I) g P x u v) :
    operatorFieldApply (I := I) (M := M) g 2 4
        (ricciQuadraticConnectionBlock g gm out (connectionDifferenceContrInsertionInnerField g gm))
        (ccTensor02Symm (I := I) (M := M) g W) =
      operatorFieldApply (I := I) (M := M) g 3 4
        (ricciQuadraticKernelDerivativeDirectTerm (I := I) (M := M) g gm W out)
        (covGrad (I := I) (M := M) g 0 2 P) := by
  simp only [ricciQuadraticKernelDerivativeDirectTerm, ricciQuadraticConnectionBlock,
    ← operatorFieldApplication_assoc,
    connectionDifferenceInsertionInnerActionCoefficient_apply g gm P W hP htie]

noncomputable def ricciQuadraticKernelDerivativeCoefficient
    (g gm : SmoothRiemannianMetric I M) (W : SmoothCcTensor g 0 2) :
    SmoothCcTensor g 3 4 :=
  ricciQuadraticKernelSum (ricciQuadraticKernelDerivativeNestedTerm g gm W)
    (ricciQuadraticKernelDerivativeDirectTerm g gm W) id

noncomputable def ricciConnectionDifferenceQuadraticDerivativeCoefficient
    (g gm : SmoothRiemannianMetric I M) (W : SmoothCcTensor g 0 2) :
    SmoothCcTensor g 3 2 :=
  ccOperatorFieldComp (I := I) (M := M) g 3 4 2
    (ricciCometricFourTraceCastG0 (I := I) g gm)
    (ricciQuadraticKernelDerivativeCoefficient (I := I) (M := M) g gm W)

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem ricciConnectionDifferenceQuadraticDerivativeCoefficient_apply
    (g gm : SmoothRiemannianMetric I M) (P W : SmoothCcTensor g 0 2)
    (hP : ∀ (x : M) (u v : TangentSpace I x),
      ccTensorBilin (I := I) g P x u v =
        ccTensorBilin (I := I) g P x v u)
    (htie : ∀ (x : M) (u v : TangentSpace I x),
      gm.inner x u v =
        g.inner x u v + ccTensorBilinSymm (I := I) g P x u v) :
    operatorFieldApply (I := I) (M := M) g 2 2
        (ricciConnectionDifferenceQuadraticTerm g gm)
        (ccTensor02Symm (I := I) (M := M) g W) =
      operatorFieldApply (I := I) (M := M) g 3 2
        (ricciConnectionDifferenceQuadraticDerivativeCoefficient (I := I) (M := M) g gm W)
        (covGrad (I := I) (M := M) g 0 2 P) := by
  have hn (mid out) :=
    ricciQuadraticKernelDerivativeNestedTerm_apply g gm P W mid out hP htie
  have hd (out) :=
    ricciQuadraticKernelDerivativeDirectTerm_apply g gm P W out hP htie
  rw [ricciConnectionDifferenceQuadraticTerm, ← operatorFieldApplication_assoc,
    ricciConnectionDifferenceQuadraticDerivativeCoefficient, ← operatorFieldApplication_assoc]
  simp only [ricciConnectionDifferenceQuadraticKernel, ricciQuadraticKernelDerivativeCoefficient,
    ricciQuadraticKernelSum, id_eq, operatorFieldApplication_add_left,
    operatorFieldApplication_reindexCoefficientInputSlots_symmetrized_input, hn, hd]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
private theorem operatorFieldApplication_ccSlotSwapField_apply
    (g : SmoothRiemannianMetric I M) (W : SmoothCcTensor g 0 2) :
    operatorFieldApply (I := I) (M := M) g 2 2
        (ccSlotSwapField (I := I) (M := M) g) W =
      domDomCongrSection (I := I) g (Equiv.swap (0 : Fin 2) 1) W := by
  apply smoothCcTensor_ext_of_unitModel (I := I) (M := M) g
  intro x
  rw [domDomCongrSection_unitModel]
  apply ContinuousMultilinearMap.ext
  intro v
  rw [unitModel, operatorFieldApplication_toSection, ContinuousLinearMap.comp_apply,
    ccSlotSwapField_toSection]
  change Tensor0SSpace.toModel
      (slotSwapFib (I := I) (M := M) x
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 2 I x from
          W.toSection x) (unitTensor (I := I) (M := M) x))) v =
    (ContinuousMultilinearMap.domDomCongr
      (Equiv.swap (0 : Fin 2) 1)
      (unitModel (I := I) (M := M) g 2 W x)) v
  rw [slotSwapFib_apply, Tensor0SSpace.toModel_ofModel,
    ContinuousMultilinearMap.domDomCongr_apply]
  rfl

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
private theorem operatorFieldApplication_ccInputSlotSymm_apply
    (g : SmoothRiemannianMetric I M) (C : SmoothCcTensor g 2 2)
    (W : SmoothCcTensor g 0 2) :
    operatorFieldApply (I := I) (M := M) g 2 2
        (ccInputSlotSymm (I := I) (M := M) g C) W =
      operatorFieldApply (I := I) (M := M) g 2 2 C
        (ccTensor02Symm (I := I) (M := M) g W) := by
  simp only [ccInputSlotSymm, ccInputSlotSymm]
  have hswap := operatorFieldApplication_ccSlotSwapField_apply (I := I) (M := M) g W
  rw [operatorFieldApplication_smul_left, operatorFieldApplication_add_left, ← operatorFieldApplication_assoc,
    hswap]
  simp only [ccTensor02Symm, ccTensor02Symm]
  rw [operatorFieldApplication_smul_right, operatorFieldApplication_add_right]

noncomputable def ricciConnectionDifferenceDerivativeCoefficient
    (g gm : SmoothRiemannianMetric I M) (W : SmoothCcTensor g 0 2) :
    SmoothCcTensor g 3 2 :=
  ricciConnectionDifferenceQuadraticDerivativeCoefficient (I := I) (M := M) g gm W +
    RicciDeTurckLowOrder.ricciConnectionDerivativeTransposedCoefficient (I := I) (M := M) g gm
      (ccTensor02Symm (I := I) (M := M) g W)

omit [SigmaCompactSpace M] in
theorem ricciConnectionDifferenceDerivativeCoefficient_apply
    (g gm : SmoothRiemannianMetric I M) (P W : SmoothCcTensor g 0 2)
    (hP : ∀ (x : M) (u v : TangentSpace I x),
      ccTensorBilin (I := I) g P x u v =
        ccTensorBilin (I := I) g P x v u)
    (htie : ∀ (x : M) (u v : TangentSpace I x),
      gm.inner x u v =
        g.inner x u v + ccTensorBilinSymm (I := I) g P x u v) :
    operatorFieldApply (I := I) (M := M) g 2 2
        (RicciDeTurckLowOrder.symmetrizedRicciConnectionDifferenceLowOrderCoefficient (I := I) (M := M) g gm P) W =
      operatorFieldApply (I := I) (M := M) g 3 2
        (ricciConnectionDifferenceDerivativeCoefficient (I := I) (M := M) g gm W)
        (covGrad (I := I) (M := M) g 0 2 P) := by
  have hsymmInput := operatorFieldApplication_ccInputSlotSymm_apply (I := I) (M := M) g
    (RicciDeTurckLowOrder.ricciConnectionDifferenceLowOrderCoefficient (I := I) (M := M) g gm P) W
  have haa := ricciConnectionDifferenceQuadraticDerivativeCoefficient_apply (I := I) (M := M) g gm P W hP htie
  have hda := RicciDeTurckLowOrder.ricciCovariantDerivativeConnectionDifferenceLowOrder_apply (I := I) (M := M) g gm P
    (ccTensor02Symm (I := I) (M := M) g W)
  rw [RicciDeTurckLowOrder.symmetrizedRicciConnectionDifferenceLowOrderCoefficient, hsymmInput,
    RicciDeTurckLowOrder.ricciConnectionDifferenceLowOrderCoefficient, operatorFieldApplication_add_left]
  rw [haa, hda]
  rw [ricciConnectionDifferenceDerivativeCoefficient, operatorFieldApplication_add_left]

end RicciDeTurckPairing
end DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral
end
end
