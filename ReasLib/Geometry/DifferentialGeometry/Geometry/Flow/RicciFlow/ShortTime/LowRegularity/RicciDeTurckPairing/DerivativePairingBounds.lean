/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.RicciDeTurckPairing.CoefficientBounds
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.RicciDeTurckPairing.MetricDifference

open DifferentialGeometry.Analysis.Sobolev
  (exists_operatorFieldComposition_jet_estimates covariantJetNormSq_add_le_sq)

section

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

open DifferentialGeometry.Integral.Connection
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Sobolev
  (covariantJetNormSq covariantJetNormSq_add_le reindexCoefficientInputSlots_sub)
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert
open DifferentialGeometry.PDE.DeTurck.RicciLinearization
open DifferentialGeometry.Analysis.Spectral.DeTurck
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Analysis.Spectral
  (covariantJetNormSq_comp_permCoeff pureTrace
    ccOperatorFieldComp operatorFieldComposition_sub_left operatorFieldComposition_sub_right ccTensorToHs
    permCoeff)

variable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

namespace RicciDeTurckPairing

private lemma second_le_three_term_sum
    (D3 D2 A : ℝ) (hD3 : 0 ≤ D3) (hD2 : 0 ≤ D2) (hA : 0 ≤ A) :
    D2 ≤ D3 + D2 + A * D2 := by
  nlinarith only [hD3, mul_nonneg hA hD2]

theorem exists_ricciQuadraticKernelDerivativeCoefficient_pairing_secondOrder_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ ρ : ℝ, ∃ B : ℝ → ℝ, 0 < ρ ∧
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B R) ∧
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
        {δ : ℝ} (_hδ_le : δ ≤ 1 / 3) (_hδ0 : 0 ≤ δ)
        (_hδT : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ)
        (_hδU : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g U) δ)
        (_hδZ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g
            (0 : SmoothCcTensor g 0 2)) δ),
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ ρ →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ ≤ ρ →
        ∀ (R A D2 D3 N : ℝ),
        0 ≤ R → 0 ≤ A → 0 ≤ D2 → 0 ≤ D3 → 0 ≤ N →
        covariantJetNormSq (I := I) (M := M) g 2 T ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 U ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 T ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 U ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 (T - U) ≤ D2 ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 (T - U) ≤ D3 ^ 2 →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (T - U)‖ ≤ N →
      covariantJetNormSq (I := I) (M := M) g 2
          (ricciQuadraticKernelDerivativeCoefficient (I := I) (M := M) g gT T -
            ricciQuadraticKernelDerivativeCoefficient (I := I) (M := M) g gU U) ≤
        (B R * (1 + A) * (D3 + D2 + A * D2 + N)) ^ 2 := by
  obtain ⟨B0, B1, hB0, hB1, houtPair⟩ :=
    connIns_sub_tame (I := I) (M := M) hDim g
      (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num : (1 : ℝ) / 3 < 1)
  obtain ⟨Bo, hBo, houtBdd⟩ := exists_connectionDifferenceContravariantInsertionField_covariantJetNormSq_two_bound (I := I) (M := M) hDim g
  obtain ⟨ρi, Bi, hρi, hBi, hinBdd⟩ :=
    exists_connectionDifferenceInsertionInnerActionCoefficient_covariantJetNormSq_two_bound (I := I) (M := M) hDim g
  obtain ⟨ρp, Bp, hρp, hBp, hinPair⟩ :=
    exists_connectionDifferenceInsertionInnerActionCoefficient_pairing_secondOrder_bound (I := I) (M := M) hDim g
  obtain ⟨Cb, hCb, _, hblk⟩ :=
    exists_operatorFieldComposition_jet_estimates hDim g 3 3 4 (Or.inr rfl)
  let Co : ℝ → ℝ := fun R => B0 R + B1 R
  let L : ℝ → ℝ := fun R => Cb * (Co R * (Bi * R) + Bo R * Bp * (1 + R))
  let B : ℝ → ℝ := fun R => 6 * L R
  let ρ : ℝ := min ρi ρp
  have hCo : ∀ R : ℝ, 0 ≤ R → 0 ≤ Co R := by
    intro R hR
    exact add_nonneg (hB0 R hR) (hB1 R hR)
  have hL : ∀ R : ℝ, 0 ≤ R → 0 ≤ L R := by
    intro R hR
    dsimp only [L]
    have hBoR := hBo R hR
    have hCoR := hCo R hR
    positivity
  have hρ : 0 < ρ := lt_min hρi hρp
  refine ⟨ρ, B, hρ,
    fun R hR => mul_nonneg (by norm_num) (hL R hR), ?_⟩
  intro gT gU T U hT hU hTtie hUtie δ hδ_le hδ0 hδT hδU hδZ
    hTn hUn R A D2 D3 N hR hA hD2 hD3 hN
    hT2 hU2 hT3 hU3 hTU2 hTU3 hTUn
  let IT : SmoothCcTensor g 3 3 :=
    connectionDifferenceInsertionInnerActionCoefficient (I := I) (M := M) g gT T
  let IU : SmoothCcTensor g 3 3 :=
    connectionDifferenceInsertionInnerActionCoefficient (I := I) (M := M) g gU U
  let OD : ℝ := B0 R * D3 + B1 R * D2 + B1 R * A * D2
  let OU : ℝ := Bo R * (1 + A)
  let ZB : ℝ := Bi * R
  let ZD : ℝ := Bp * (D2 + R * N)
  let D : ℝ := D3 + D2 + A * D2
  let S : ℝ := (1 + A) * (D + N)
  let Q : ℝ := (L R * S) ^ 2
  have hOD : 0 ≤ OD := by
    dsimp only [OD]
    exact add_nonneg
      (add_nonneg (mul_nonneg (hB0 R hR) hD3)
        (mul_nonneg (hB1 R hR) hD2))
      (mul_nonneg (mul_nonneg (hB1 R hR) hA) hD2)
  have hOU : 0 ≤ OU := by
    dsimp only [OU]
    exact mul_nonneg (hBo R hR) (add_nonneg (by norm_num) hA)
  have hZB : 0 ≤ ZB := mul_nonneg hBi hR
  have hZD : 0 ≤ ZD := mul_nonneg hBp (add_nonneg hD2 (mul_nonneg hR hN))
  have hD : 0 ≤ D := by
    dsimp only [D]
    exact add_nonneg (add_nonneg hD3 hD2) (mul_nonneg hA hD2)
  have hTni : ‖ccTensorToHs (I := I) (M := M) g 2
      (2 : ℝ) T‖ ≤ ρi := hTn.trans (min_le_left _ _)
  have hTnp : ‖ccTensorToHs (I := I) (M := M) g 2
      (2 : ℝ) T‖ ≤ ρp := hTn.trans (min_le_right _ _)
  have hUnp : ‖ccTensorToHs (I := I) (M := M) g 2
      (2 : ℝ) U‖ ≤ ρp := hUn.trans (min_le_right _ _)
  have hIT : covariantJetNormSq (I := I) (M := M) g 2 IT ≤ (Bi * R) ^ 2 := by
    simpa only [IT] using
      hinBdd gT T T hT hT hTtie R hR hT2 hTni
  have hIdiff : covariantJetNormSq (I := I) (M := M) g 2 (IT - IU) ≤
      (Bp * (D2 + R * N)) ^ 2 := by
    simpa only [IT, IU] using
      hinPair gT gU T U hT hU hTtie hUtie hTnp hUnp
        R D2 N hR hD2 hN hU2 hTU2 hTUn
  have hoDiff : covariantJetNormSq (I := I) (M := M) g 2
      (connectionDifferenceContravariantInsertionField (I := I) g gT -
        connectionDifferenceContravariantInsertionField (I := I) g gU) ≤ OD ^ 2 := by
    simpa only [OD] using
      houtPair gT gU T U hT hU hTtie hUtie
        hδ_le hδ0 hδT hδ_le hδ0 hδU
        R A D2 D3 hR hA hD2 hD3 hU2 hT3 hTU2 hTU3
  have hoU : covariantJetNormSq (I := I) (M := M) g 2
      (connectionDifferenceContravariantInsertionField (I := I) g gU) ≤ OU ^ 2 := by
    simpa only [OU] using
      houtBdd gU U hU hUtie hδ_le hδ0 hδU hδZ
        R A hR hA hU2 hU3
  have hD2D : D2 ≤ D := by
    dsimp only [D]
    exact second_le_three_term_sum D3 D2 A hD3 hD2 hA
  have hDS : D ≤ S := by
    have hDN : D ≤ D + N := le_add_of_nonneg_right hN
    have hmul : D + N ≤ (1 + A) * (D + N) := by
      have h1A : 1 ≤ 1 + A := le_add_of_nonneg_right hA
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right h1A (add_nonneg hD hN)
    exact hDN.trans hmul
  have hDR : D2 + R * N ≤ (1 + R) * (D + N) := by
    have hNsum : N ≤ D + N := le_add_of_nonneg_left hD
    calc
      D2 + R * N ≤ D + R * (D + N) :=
        add_le_add hD2D (mul_le_mul_of_nonneg_left hNsum hR)
      _ ≤ (D + N) + R * (D + N) :=
        add_le_add (le_add_of_nonneg_right hN) le_rfl
      _ = (1 + R) * (D + N) := by ring
  have hODle : OD ≤ Co R * D := by
    have hgap : Co R * D = OD +
        (B0 R * D2 + B0 R * A * D2 + B1 R * D3) := by
      simp only [Co, D, OD]
      ring
    rw [hgap]
    exact le_add_of_nonneg_right
      (add_nonneg
        (add_nonneg (mul_nonneg (hB0 R hR) hD2)
          (mul_nonneg (mul_nonneg (hB0 R hR) hA) hD2))
        (mul_nonneg (hB1 R hR) hD3))
  have hlead : Cb * (OD * ZB + OU * ZD) ≤ L R * S := by
    let c1 : ℝ := Co R * ZB
    let c2 : ℝ := Bo R * Bp * (1 + R)
    have hfirst : OD * ZB ≤ c1 * S := by
      calc
        OD * ZB ≤ (Co R * D) * ZB := mul_le_mul_of_nonneg_right hODle hZB
        _ = c1 * D := by unfold c1; ring
        _ ≤ c1 * S := mul_le_mul_of_nonneg_left hDS (mul_nonneg (hCo R hR) hZB)
    have hsecond : OU * ZD ≤ c2 * S := by
      calc
        OU * ZD = (OU * Bp) * (D2 + R * N) := by unfold ZD; ring
        _ ≤ (OU * Bp) * ((1 + R) * (D + N)) :=
          mul_le_mul_of_nonneg_left hDR (mul_nonneg hOU hBp)
        _ = c2 * S := by simp only [OU, c2, S]; ring
    calc
      _ ≤ Cb * (c1 * S + c2 * S) :=
        mul_le_mul_of_nonneg_left (add_le_add hfirst hsecond) hCb
      _ = L R * S := by simp only [L, c1, c2, ZB]; ring
  have hblkFin (pm : Equiv.Perm (Fin 4)) (ZT ZU : SmoothCcTensor g 3 3)
      (hZT : covariantJetNormSq g 2 ZT ≤ ZB ^ 2)
      (hZD' : covariantJetNormSq g 2 (ZT - ZU) ≤ ZD ^ 2) :
      covariantJetNormSq g 2
          (ricciQuadraticConnectionBlock g gT pm ZT -
            ricciQuadraticConnectionBlock g gU pm ZU) ≤ Q := by
    rw [ricciQuadraticConnectionBlock, ricciQuadraticConnectionBlock,
      ← operatorFieldComposition_sub_right, covariantJetNormSq_comp_permCoeff]
    refine (hblk _ _ ZT ZU OD OU ZB ZD hOD hOU hZB hZD hoDiff hoU hZT hZD').trans ?_
    exact pow_le_pow_left₀
      (mul_nonneg hCb (add_nonneg (mul_nonneg hOD hZB) (mul_nonneg hOU hZD))) hlead 2
  unfold ricciQuadraticKernelDerivativeCoefficient
  rw [ricciQuadraticKernelSum_sub]
  refine le_trans (b := 36 * Q) ?_ ?_
  · refine ricciQuadraticKernelSum_le (fun X : SmoothCcTensor g 3 4 => covariantJetNormSq g 2 X)
      _ _ _ Q (DifferentialGeometry.Analysis.Sobolev.covariantJetNormSq_sum_le_card_mul_sum
        g 2 Finset.univ) (fun _ => rfl) ?_ ?_
    · intro mid out
      unfold ricciQuadraticKernelDerivativeNestedTerm
      refine hblkFin out _ _ ?_ ?_
      · rw [covariantJetNormSq_comp_permCoeff]
        exact hIT
      · rw [← operatorFieldComposition_sub_right, covariantJetNormSq_comp_permCoeff]
        exact hIdiff
    · exact fun out => hblkFin out IT IU hIT hIdiff
  exact le_of_eq (by simp only [Q, B, S, D]; ring)

theorem exists_ricciConnectionDifferenceQuadraticDerivativeCoefficient_pairing_secondOrder_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ ρ : ℝ, ∃ B : ℝ → ℝ, 0 < ρ ∧
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B R) ∧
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
        {δ : ℝ} (_hδ_le : δ ≤ 1 / 3) (_hδ0 : 0 ≤ δ)
        (_hδT : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ)
        (_hδU : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g U) δ)
        (_hδZ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g
            (0 : SmoothCcTensor g 0 2)) δ),
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ ρ →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ ≤ ρ →
        ∀ (R A D2 D3 N : ℝ),
        0 ≤ R → 0 ≤ A → 0 ≤ D2 → 0 ≤ D3 → 0 ≤ N →
        covariantJetNormSq (I := I) (M := M) g 2 T ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 U ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 T ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 U ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 (T - U) ≤ D2 ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 (T - U) ≤ D3 ^ 2 →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (T - U)‖ ≤ N →
      covariantJetNormSq (I := I) (M := M) g 2
          (ricciConnectionDifferenceQuadraticDerivativeCoefficient (I := I) (M := M) g gT T -
            ricciConnectionDifferenceQuadraticDerivativeCoefficient (I := I) (M := M) g gU U) ≤
        (B R * (1 + A) * (D3 + D2 + A * D2 + N)) ^ 2 := by
  obtain ⟨ρkp, Bp, hρkp, hBp, hkerPair⟩ :=
    exists_ricciQuadraticKernelDerivativeCoefficient_pairing_secondOrder_bound
      (I := I) (M := M) hDim g
  obtain ⟨ρkb, Bk, hρkb, hBk, hkerBdd⟩ :=
    exists_ricciQuadraticKernelDerivativeCoefficient_covariantJetNormSq_two_bound (I := I) (M := M) hDim g
  obtain ⟨ρt, Ct, Bt, hρt, hCt, hBt, ht⟩ := ricciFourTrace_h2_bounds hDim g
  obtain ⟨Ca, hCa, _, happ⟩ :=
    exists_operatorFieldComposition_jet_estimates hDim g 3 4 2 (Or.inr rfl)
  let ρ : ℝ := min ρkp (min ρkb ρt)
  let B : ℝ → ℝ := fun R =>
    Ca * (Ct * Bk R + Bt * Bp R)
  have hρ : 0 < ρ := lt_min hρkp (lt_min hρkb hρt)
  have hB : ∀ R : ℝ, 0 ≤ R → 0 ≤ B R := by
    intro R hR
    exact mul_nonneg hCa
      (add_nonneg (mul_nonneg hCt (hBk R hR))
        (mul_nonneg hBt (hBp R hR)))
  refine ⟨ρ, B, hρ, hB, ?_⟩
  intro gT gU T U hT hU hTtie hUtie δ hδ_le hδ0 hδT hδU hδZ
    hTn hUn R A D2 D3 N hR hA hD2 hD3 hN
    hT2 hU2 hT3 hU3 hTU2 hTU3 hTUn
  let FT : SmoothCcTensor g 4 2 :=
    ricciCometricFourTraceCastG0 (I := I) g gT
  let FU : SmoothCcTensor g 4 2 :=
    ricciCometricFourTraceCastG0 (I := I) g gU
  let KT : SmoothCcTensor g 3 4 := ricciQuadraticKernelDerivativeCoefficient (I := I) (M := M) g gT T
  let KU : SmoothCcTensor g 3 4 := ricciQuadraticKernelDerivativeCoefficient (I := I) (M := M) g gU U
  let D : ℝ := D3 + D2 + A * D2 + N
  have hD : 0 ≤ D := by
    dsimp only [D]
    exact add_nonneg
      (add_nonneg (add_nonneg hD3 hD2) (mul_nonneg hA hD2)) hN
  have hTkp : ‖ccTensorToHs (I := I) (M := M) g 2
      (2 : ℝ) T‖ ≤ ρkp := hTn.trans (min_le_left _ _)
  have hUkp : ‖ccTensorToHs (I := I) (M := M) g 2
      (2 : ℝ) U‖ ≤ ρkp := hUn.trans (min_le_left _ _)
  have hTkb : ‖ccTensorToHs (I := I) (M := M) g 2
      (2 : ℝ) T‖ ≤ ρkb :=
    hTn.trans ((min_le_right _ _).trans (min_le_left _ _))
  have ht' := ht.mono (show ρ ≤ ρt from (min_le_right _ _).trans (min_le_right _ _))
  have hFdiff : covariantJetNormSq (I := I) (M := M) g 2 (FT - FU) ≤
      (Ct * N) ^ 2 := by
    have hraw := ht'.sub_le T U gT gU hTtie hUtie hTn hUn
    exact hraw.trans
      (pow_le_pow_left₀ (mul_nonneg hCt (norm_nonneg _))
        (mul_le_mul_of_nonneg_left hTUn hCt) 2)
  have hFU : covariantJetNormSq (I := I) (M := M) g 2 FU ≤ Bt ^ 2 := by
    simpa only [FU] using ht'.le U gU hUtie hUn
  have hKT : covariantJetNormSq (I := I) (M := M) g 2 KT ≤
      (Bk R * (1 + A)) ^ 2 := by
    simpa only [KT] using
      hkerBdd gT T T hT hT hTtie hδ_le hδ0 hδT hδZ
        R A hR hA hT2 hT3 hT2 hTkb
  have hKdiff : covariantJetNormSq (I := I) (M := M) g 2 (KT - KU) ≤
      (Bp R * (1 + A) * D) ^ 2 := by
    simpa only [KT, KU, D] using
      hkerPair gT gU T U hT hU hTtie hUtie
        hδ_le hδ0 hδT hδU hδZ hTkp hUkp
        R A D2 D3 N hR hA hD2 hD3 hN
        hT2 hU2 hT3 hU3 hTU2 hTU3 hTUn
  have hNle : N ≤ D := by
    dsimp only [D]
    exact le_add_of_nonneg_left
      (add_nonneg (add_nonneg hD3 hD2) (mul_nonneg hA hD2))
  have hk := hBk R hR
  have hp := hBp R hR
  have h := happ FT FU KT KU (Ct * N) Bt (Bk R * (1 + A)) (Bp R * (1 + A) * D)
    (by positivity) hBt (by positivity) (by positivity) hFdiff hFU hKT hKdiff
  refine h.trans (pow_le_pow_left₀ (by positivity) ?_ 2)
  change _ ≤ B R * (1 + A) * D
  dsimp only [B]
  linarith only [mul_le_mul_of_nonneg_left hNle
    (show 0 ≤ Ca * Ct * Bk R * (1 + A) by positivity)]

end RicciDeTurckPairing
end DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral
end
end

section

noncomputable section

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

open DifferentialGeometry.Integral.Connection
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Sobolev
  (covariantJetNormSq covariantJetNormSq_add_le covariantJetNormSq_nonneg covariantJetNormSq_smul
    covariantJetNormSq_sub_le)
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert
open DifferentialGeometry.PDE.DeTurck.RicciLinearization
open DifferentialGeometry.Analysis.Spectral.DeTurck
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Analysis.Spectral
  (operatorFieldApply operatorFieldApplication_sub_left ccOperatorFieldComp
    operatorFieldComposition_sub_left operatorFieldComposition_sub_right
    operatorFieldComposition_zero_eq_operatorFieldApply metricComparisonEndomorphismField)
open DifferentialGeometry.Geometry.Connection (slotInsertEndoCc)

private lemma one_add_square_le_square_one_add (x : ℝ) (hx : 0 ≤ x) :
    1 + x ^ 2 ≤ (1 + x) ^ 2 := by
  nlinarith only [hx]

variable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

namespace RicciDeTurckPairing

theorem exists_ricciConnectionDifferenceDerivativeMetricWeight_pairing_secondOrder_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ B : ℝ → ℝ, (∀ R : ℝ, 0 ≤ R → 0 ≤ B R) ∧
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
        {δ : ℝ} (_hδ_le : δ ≤ 1 / 3) (_hδ0 : 0 ≤ δ)
        (_hδT : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ)
        (_hδU : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g U) δ)
        (R D2 : ℝ), 0 ≤ R → 0 ≤ D2 →
        covariantJetNormSq (I := I) (M := M) g 2 T ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 U ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 (T - U) ≤ D2 ^ 2 →
      covariantJetNormSq (I := I) (M := M) g 2
          (RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeMetricWeight (I := I) (M := M) g gT T -
            RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeMetricWeight (I := I) (M := M) g gU U) ≤
        (B R * D2) ^ 2 := by
  obtain ⟨Be, hBe, hslotB⟩ :=
    RicciDeTurckLowOrder.exists_metricComparisonEndomorphism_slot_one_covariantJetNormSq_two_bound (I := I) (M := M) g
      (δ₀ := (1 : ℝ) / 3) (by norm_num) (by norm_num)
  obtain ⟨Bed, hBed, hslotD⟩ :=
    exists_slotInsertEndoCc_metricComparisonEndomorphismField_covariantJetNormSq_difference_bound (I := I) (M := M) hDim g
      (δ₀ := (1 : ℝ) / 3) (by norm_num) (by norm_num)
  obtain ⟨C, hC, _, happ⟩ :=
    exists_operatorFieldComposition_jet_estimates hDim g 0 2 2 (Or.inr rfl)
  let B : ℝ → ℝ := fun R => C * (Bed R * R + Be R)
  have hB : ∀ R : ℝ, 0 ≤ R → 0 ≤ B R := by
    intro R hR
    exact mul_nonneg hC
      (add_nonneg (mul_nonneg (hBed R hR) hR) (hBe R hR))
  refine ⟨B, hB, ?_⟩
  intro gT gU T U hT hU hTtie hUtie δ hδ_le hδ0 hδT hδU
    R D2 hR hD2 hT2 hU2 hTU2
  let ET : SmoothCcTensor g 2 2 :=
    slotInsertEndoCc (I := I) (M := M) g 1
      (metricComparisonEndomorphismField (I := I) (M := M) g gT)
  let EU : SmoothCcTensor g 2 2 :=
    slotInsertEndoCc (I := I) (M := M) g 1
      (metricComparisonEndomorphismField (I := I) (M := M) g gU)
  have hEU :
      covariantJetNormSq (I := I) (M := M) g 2 EU ≤ (Be R) ^ 2 := by
    simpa only [EU] using
      hslotB gU U hU hUtie hδ_le hδ0 hδU R hR hU2
  have hEdiff :
      covariantJetNormSq (I := I) (M := M) g 2 (ET - EU) ≤
        (Bed R * D2) ^ 2 := by
    simpa only [ET, EU] using
      hslotD gT gU T U hT hU hTtie hUtie
        hδ_le hδ0 hδT hδ_le hδ0 hδU
        R D2 hR hD2 hT2 hU2 hTU2
  have h := happ ET EU T U (Bed R * D2) (Be R) R D2
    (mul_nonneg (hBed R hR) hD2) (hBe R hR) hR hD2 hEdiff hEU hT2 hTU2
  rw [operatorFieldComposition_zero_eq_operatorFieldApply,
    operatorFieldComposition_zero_eq_operatorFieldApply] at h
  exact h.trans_eq (by dsimp only [B]; ring)

theorem exists_ricciConnectionDifferenceDerivativeTransposedCoefficient_pairing_secondOrder_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ B : ℝ → ℝ, (∀ R : ℝ, 0 ≤ R → 0 ≤ B R) ∧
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
        {δ : ℝ} (_hδ_le : δ ≤ 1 / 3) (_hδ0 : 0 ≤ δ)
        (_hδT : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ)
        (_hδU : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g U) δ)
        (R D2 : ℝ), 0 ≤ R → 0 ≤ D2 →
        covariantJetNormSq (I := I) (M := M) g 2 T ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 U ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 (T - U) ≤ D2 ^ 2 →
      covariantJetNormSq (I := I) (M := M) g 2
          (RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeTransposedCoefficient (I := I) (M := M) g gT T -
            RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeTransposedCoefficient (I := I) (M := M) g gU U) ≤
        (B R * D2) ^ 2 := by
  obtain ⟨Bw, hBw, hweight⟩ :=
    exists_ricciConnectionDifferenceDerivativeMetricWeight_pairing_secondOrder_bound
      (I := I) (M := M) hDim g
  obtain ⟨Cm, hCm, hmono⟩ :=
    curv_pair_h2 (I := I) (M := M) hDim g
  let B : ℝ → ℝ := fun R => 2 * Cm * Bw R
  have hB : ∀ R : ℝ, 0 ≤ R → 0 ≤ B R := by
    intro R hR
    exact mul_nonneg (mul_nonneg (by norm_num) hCm) (hBw R hR)
  refine ⟨B, hB, ?_⟩
  intro gT gU T U hT hU hTtie hUtie δ hδ_le hδ0 hδT hδU
    R D2 hR hD2 hT2 hU2 hTU2
  let WT : SmoothCcTensor g 0 2 :=
    RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeMetricWeight (I := I) (M := M) g gT T
  let WU : SmoothCcTensor g 0 2 :=
    RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeMetricWeight (I := I) (M := M) g gU U
  let z : ℝ := Cm * (Bw R * D2)
  have hz0 : 0 ≤ z :=
    mul_nonneg hCm (mul_nonneg (hBw R hR) hD2)
  have hWdiff :
      covariantJetNormSq (I := I) (M := M) g 2 (WT - WU) ≤
        (Bw R * D2) ^ 2 := by
    simpa only [WT, WU] using
      hweight gT gU T U hT hU hTtie hUtie hδ_le hδ0 hδT hδU
        R D2 hR hD2 hT2 hU2 hTU2
  have hMono (σ : Equiv.Perm (Fin 4)) :
      covariantJetNormSq (I := I) (M := M) g 2
          (RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeTransposedMonomial (I := I) (M := M) g gT T σ -
            RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeTransposedMonomial (I := I) (M := M) g gU U σ) ≤
        z ^ 2 := by
    simpa only [RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeTransposedMonomial, WT, WU, z] using
      hmono WT WU σ (Bw R * D2)
        (mul_nonneg (hBw R hR) hD2) hWdiff
  let XA : SmoothCcTensor g 4 2 :=
    RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeTransposedMonomial (I := I) (M := M)
        g gT T RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeCyclicPermutation -
      RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeTransposedMonomial (I := I) (M := M)
        g gU U RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeCyclicPermutation
  let XB : SmoothCcTensor g 4 2 :=
    RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeTransposedMonomial (I := I) (M := M)
        g gT T RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeFirstPairSwap -
      RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeTransposedMonomial (I := I) (M := M)
        g gU U RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeFirstPairSwap
  have hXA : covariantJetNormSq (I := I) (M := M) g 2 XA ≤ z ^ 2 := by
    simpa only [XA] using hMono RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeCyclicPermutation
  have hXB : covariantJetNormSq (I := I) (M := M) g 2 XB ≤ z ^ 2 := by
    simpa only [XB] using hMono RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeFirstPairSwap
  have hsplit :
      RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeTransposedCoefficient (I := I) (M := M) g gT T -
          RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeTransposedCoefficient (I := I) (M := M) g gU U =
        XA - XB := by
    simp only [RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeTransposedCoefficient, XA, XB]
    module
  rw [hsplit]
  refine (covariantJetNormSq_sub_le (I := I) (M := M) g 2 XA XB).trans ?_
  dsimp only [B]
  dsimp only [z] at hXA hXB
  linarith only [hXA, hXB]

theorem exists_ricciConnectionDerivativeTransposedCoefficient_pairing_secondOrder_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ B : ℝ → ℝ, (∀ R : ℝ, 0 ≤ R → 0 ≤ B R) ∧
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
        {δ : ℝ} (_hδ_le : δ ≤ 1 / 3) (_hδ0 : 0 ≤ δ)
        (_hδT : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ)
        (_hδU : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g U) δ)
        (_hδZ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g
            (0 : SmoothCcTensor g 0 2)) δ)
        (R A D2 D3 : ℝ),
        0 ≤ R → 0 ≤ A → 0 ≤ D2 → 0 ≤ D3 →
        covariantJetNormSq (I := I) (M := M) g 2 T ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 U ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 T ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 U ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 (T - U) ≤ D2 ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 (T - U) ≤ D3 ^ 2 →
      covariantJetNormSq (I := I) (M := M) g 2
          (RicciDeTurckLowOrder.ricciConnectionDerivativeTransposedCoefficient (I := I) (M := M) g gT T -
            RicciDeTurckLowOrder.ricciConnectionDerivativeTransposedCoefficient (I := I) (M := M) g gU U) ≤
        (B R * (1 + A) * (D3 + D2 + A * D2)) ^ 2 := by
  obtain ⟨Bt, hBt, htransD⟩ :=
    exists_ricciConnectionDifferenceDerivativeTransposedCoefficient_pairing_secondOrder_bound
      (I := I) (M := M) hDim g
  obtain ⟨Kd, hKd, hdagB⟩ :=
    exists_ricciConnectionDerivativeCoefficient_covariantJetNormSq_two_radiusFree_bound (I := I) (M := M) hDim g
      (δ₀ := (1 : ℝ) / 3) (by norm_num) (by norm_num)
  obtain ⟨Bd, hBd, hdagD⟩ :=
    exists_ricciConnectionDerivativeCoefficient_covariantJetNormSq_tame_difference_bound
      (I := I) (M := M) hDim g
      (δ₀ := (1 : ℝ) / 3) (by norm_num) (by norm_num)
  obtain ⟨Ca, hCa, _, happ⟩ :=
    exists_operatorFieldComposition_jet_estimates hDim g 3 4 2 (Or.inr rfl)
  let C0 : SmoothCcTensor g 4 2 :=
    RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeTransposedCoefficient (I := I) (M := M) g g
      (0 : SmoothCcTensor g 0 2)
  let J0 : ℝ := covariantJetNormSq (I := I) (M := M) g 2 C0
  let S0 : ℝ := Real.sqrt J0
  let Sd : ℝ := Real.sqrt Kd
  let Tu : ℝ → ℝ := fun R => Bt R * R + S0
  let B : ℝ → ℝ := fun R =>
    Ca * (Bt R * Sd + Tu R * Bd R)
  have hJ0 : 0 ≤ J0 :=
    covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g C0
  have hS0 : 0 ≤ S0 := Real.sqrt_nonneg _
  have hS0sq : S0 ^ 2 = J0 := by
    simpa only [S0] using Real.sq_sqrt hJ0
  have hSd : 0 ≤ Sd := Real.sqrt_nonneg _
  have hSdsq : Sd ^ 2 = Kd := by
    simpa only [Sd] using Real.sq_sqrt hKd
  have hTu : ∀ R : ℝ, 0 ≤ R → 0 ≤ Tu R := by
    intro R hR
    exact add_nonneg (mul_nonneg (hBt R hR) hR) hS0
  have hB : ∀ R : ℝ, 0 ≤ R → 0 ≤ B R := by
    intro R hR
    exact mul_nonneg hCa
      (add_nonneg (mul_nonneg (hBt R hR) hSd)
        (mul_nonneg (hTu R hR) (hBd R hR)))
  refine ⟨B, hB, ?_⟩
  intro gT gU T U hT hU hTtie hUtie δ hδ_le hδ0 hδT hδU hδZ
    R A D2 D3 hR hA hD2 hD3 hT2 hU2 hT3 hU3 hTU2 hTU3
  let CT : SmoothCcTensor g 4 2 :=
    RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeTransposedCoefficient (I := I) (M := M) g gT T
  let CU : SmoothCcTensor g 4 2 :=
    RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeTransposedCoefficient (I := I) (M := M) g gU U
  let DT : SmoothCcTensor g 3 4 :=
    RicciDeTurckLowOrder.ricciConnectionDerivativeCoefficient (I := I) (M := M) g gT
  let DU : SmoothCcTensor g 3 4 :=
    RicciDeTurckLowOrder.ricciConnectionDerivativeCoefficient (I := I) (M := M) g gU
  let Q : ℝ := D3 + D2 + A * D2
  have hQ : 0 ≤ Q :=
    add_nonneg (add_nonneg hD3 hD2) (mul_nonneg hA hD2)
  have h1A : 0 ≤ 1 + A := add_nonneg (by norm_num) hA
  have hCTU :
      covariantJetNormSq (I := I) (M := M) g 2 (CT - CU) ≤
        (Bt R * D2) ^ 2 := by
    simpa only [CT, CU] using
      htransD gT gU T U hT hU hTtie hUtie hδ_le hδ0 hδT hδU
        R D2 hR hD2 hT2 hU2 hTU2
  have hzeroSymm : ∀ (x : M) (u v : TangentSpace I x),
      ccTensorBilin (I := I) g (0 : SmoothCcTensor g 0 2) x u v =
        ccTensorBilin (I := I) g (0 : SmoothCcTensor g 0 2) x v u := by
    intro x u v
    rw [ccTensorBilin_zero, ccTensorBilin_zero]
  have hzeroTie : ∀ (x : M) (u v : TangentSpace I x),
      g.inner x u v =
        g.inner x u v + ccTensorBilinSymm (I := I) g
          (0 : SmoothCcTensor g 0 2) x u v := by
    intro x u v
    rw [ccTensorBilinSymm_apply, ccTensorBilin_zero,
      ccTensorBilin_zero]
    ring
  have h02 :
      covariantJetNormSq (I := I) (M := M) g 2
          (0 : SmoothCcTensor g 0 2) ≤ (0 : ℝ) ^ 2 := by
    rw [show (0 : SmoothCcTensor g 0 2) =
        (0 : ℝ) • T by simp, covariantJetNormSq_smul]
    norm_num
  have hU0 :
      covariantJetNormSq (I := I) (M := M) g 2
          (U - (0 : SmoothCcTensor g 0 2)) ≤ R ^ 2 := by
    simpa only [sub_zero] using hU2
  have h02R :
      covariantJetNormSq (I := I) (M := M) g 2
          (0 : SmoothCcTensor g 0 2) ≤ R ^ 2 := by
    exact h02.trans (by norm_num; exact sq_nonneg R)
  have hCU0 :
      covariantJetNormSq (I := I) (M := M) g 2 (CU - C0) ≤
        (Bt R * R) ^ 2 := by
    simpa only [CU, C0] using
      htransD gU g U (0 : SmoothCcTensor g 0 2)
        hU hzeroSymm hUtie hzeroTie hδ_le hδ0 hδU hδZ
        R R hR hR hU2 h02R hU0
  have hCU :
      covariantJetNormSq (I := I) (M := M) g 2 CU ≤ (Tu R) ^ 2 := by
    rw [show CU = (CU - C0) + C0 by abel]
    exact covariantJetNormSq_add_le_sq g (mul_nonneg (hBt R hR) hR) hS0 hCU0 hS0sq.ge
  have hDT0 :
      covariantJetNormSq (I := I) (M := M) g 2 DT ≤
        Kd * (1 + A ^ 2) := by
    refine (hdagB gT T hT hTtie hδ_le hδ0 hδT).trans ?_
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hT3) hKd
  have hDT :
      covariantJetNormSq (I := I) (M := M) g 2 DT ≤
        (Sd * (1 + A)) ^ 2 := by
    refine hDT0.trans ?_
    rw [mul_pow, hSdsq]
    exact mul_le_mul_of_nonneg_left
      (one_add_square_le_square_one_add A hA) hKd
  have hDD :
      covariantJetNormSq (I := I) (M := M) g 2 (DT - DU) ≤
        (Bd R * Q) ^ 2 := by
    simpa only [DT, DU, Q] using
      hdagD gT gU T U hT hU hTtie hUtie
        hδ_le hδ0 hδT hδ_le hδ0 hδU
        R A D2 D3 hR hA hD2 hD3
        hT2 hU2 hT3 hU3 hTU2 hTU3
  have hD2Q : D2 ≤ Q := second_le_three_term_sum D3 D2 A hD3 hD2 hA
  have ht := hBt R hR
  have hu := hTu R hR
  have hd := hBd R hR
  have h := happ CT CU DT DU (Bt R * D2) (Tu R) (Sd * (1 + A)) (Bd R * Q)
    (by positivity) hu (by positivity) (by positivity) hCTU hCU hDT hDD
  refine h.trans (pow_le_pow_left₀ (by positivity) ?_ 2)
  change _ ≤ B R * (1 + A) * Q
  dsimp only [B]
  linarith only [mul_le_mul_of_nonneg_left hD2Q
      (show 0 ≤ Ca * Bt R * Sd * (1 + A) by positivity),
    show 0 ≤ Ca * Tu R * Bd R * A * Q by positivity]

end RicciDeTurckPairing
end DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral
end
end

section

noncomputable section

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

open DifferentialGeometry.Integral.Connection
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Sobolev (covariantJetNormSq covariantJetNormSq_add_le)
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert
open DifferentialGeometry.PDE.DeTurck.RicciLinearization
open DifferentialGeometry.Analysis.Spectral.DeTurck
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Analysis.Spectral
  (ccTensorToHs ccTensor02Symm_eq_self)

variable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

namespace RicciDeTurckPairing

theorem exists_ricciConnectionDifferenceDerivativeCoefficient_pairing_secondOrder_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ ρ : ℝ, ∃ B : ℝ → ℝ, 0 < ρ ∧
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B R) ∧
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
        {δ : ℝ} (_hδ_le : δ ≤ 1 / 3) (_hδ0 : 0 ≤ δ)
        (_hδT : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ)
        (_hδU : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g U) δ)
        (_hδZ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g
            (0 : SmoothCcTensor g 0 2)) δ),
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ ρ →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ ≤ ρ →
        ∀ (R A D2 D3 N : ℝ),
        0 ≤ R → 0 ≤ A → 0 ≤ D2 → 0 ≤ D3 → 0 ≤ N →
        covariantJetNormSq (I := I) (M := M) g 2 T ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 U ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 T ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 U ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 (T - U) ≤ D2 ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 (T - U) ≤ D3 ^ 2 →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (T - U)‖ ≤ N →
      covariantJetNormSq (I := I) (M := M) g 2
          (ricciConnectionDifferenceDerivativeCoefficient (I := I) (M := M) g gT T -
            ricciConnectionDifferenceDerivativeCoefficient (I := I) (M := M) g gU U) ≤
        (B R * (1 + A) * (D3 + D2 + A * D2 + N)) ^ 2 := by
  obtain ⟨ρ, Ba, hρ, hBa, haa⟩ :=
    exists_ricciConnectionDifferenceQuadraticDerivativeCoefficient_pairing_secondOrder_bound
      (I := I) (M := M) hDim g
  obtain ⟨Bd, hBd, hda⟩ :=
    exists_ricciConnectionDerivativeTransposedCoefficient_pairing_secondOrder_bound
      (I := I) (M := M) hDim g
  let B : ℝ → ℝ := fun R => 2 * (Ba R + Bd R)
  have hB : ∀ R : ℝ, 0 ≤ R → 0 ≤ B R := by
    intro R hR
    exact mul_nonneg (by norm_num) (add_nonneg (hBa R hR) (hBd R hR))
  refine ⟨ρ, B, hρ, hB, ?_⟩
  intro gT gU T U hT hU hTtie hUtie δ hδ_le hδ0 hδT hδU hδZ
    hTn hUn R A D2 D3 N hR hA hD2 hD3 hN
    hT2 hU2 hT3 hU3 hTU2 hTU3 hTUn
  let Q : ℝ := D3 + D2 + A * D2
  let D : ℝ := Q + N
  let x : ℝ := Ba R * (1 + A) * D
  let y : ℝ := Bd R * (1 + A) * D
  have hQ : 0 ≤ Q :=
    add_nonneg (add_nonneg hD3 hD2) (mul_nonneg hA hD2)
  have hD : 0 ≤ D := add_nonneg hQ hN
  have hQD : Q ≤ D := le_add_of_nonneg_right hN
  have h1A : 0 ≤ 1 + A := add_nonneg (by norm_num) hA
  have hx0 : 0 ≤ x := mul_nonneg (mul_nonneg (hBa R hR) h1A) hD
  have hy0 : 0 ≤ y := mul_nonneg (mul_nonneg (hBd R hR) h1A) hD
  have hsymmT : ccTensor02Symm (I := I) (M := M) g T = T :=
    ccTensor02Symm_eq_self (I := I) (M := M) g T hT
  have hsymmU : ccTensor02Symm (I := I) (M := M) g U = U :=
    ccTensor02Symm_eq_self (I := I) (M := M) g U hU
  have haa' : covariantJetNormSq (I := I) (M := M) g 2
      (ricciConnectionDifferenceQuadraticDerivativeCoefficient (I := I) (M := M) g gT T -
        ricciConnectionDifferenceQuadraticDerivativeCoefficient (I := I) (M := M) g gU U) ≤ x ^ 2 := by
    simpa only [x, D, Q, add_assoc] using
      haa gT gU T U hT hU hTtie hUtie hδ_le hδ0 hδT hδU hδZ
        hTn hUn R A D2 D3 N hR hA hD2 hD3 hN
        hT2 hU2 hT3 hU3 hTU2 hTU3 hTUn
  have hda0 := hda gT gU T U hT hU hTtie hUtie
    hδ_le hδ0 hδT hδU hδZ R A D2 D3
    hR hA hD2 hD3 hT2 hU2 hT3 hU3 hTU2 hTU3
  have hscale : 0 ≤ Bd R * (1 + A) := mul_nonneg (hBd R hR) h1A
  have hda' : covariantJetNormSq (I := I) (M := M) g 2
      (RicciDeTurckLowOrder.ricciConnectionDerivativeTransposedCoefficient (I := I) (M := M) g gT T -
        RicciDeTurckLowOrder.ricciConnectionDerivativeTransposedCoefficient (I := I) (M := M) g gU U) ≤ y ^ 2 := by
    refine hda0.trans ?_
    exact pow_le_pow_left₀ (mul_nonneg hscale hQ)
      (mul_le_mul_of_nonneg_left hQD hscale) 2
  have hsplit :
      ricciConnectionDifferenceDerivativeCoefficient (I := I) (M := M) g gT T -
          ricciConnectionDifferenceDerivativeCoefficient (I := I) (M := M) g gU U =
        (ricciConnectionDifferenceQuadraticDerivativeCoefficient (I := I) (M := M) g gT T -
          ricciConnectionDifferenceQuadraticDerivativeCoefficient (I := I) (M := M) g gU U) +
        (RicciDeTurckLowOrder.ricciConnectionDerivativeTransposedCoefficient (I := I) (M := M) g gT T -
          RicciDeTurckLowOrder.ricciConnectionDerivativeTransposedCoefficient (I := I) (M := M) g gU U) := by
    simp only [ricciConnectionDifferenceDerivativeCoefficient, hsymmT, hsymmU]
    module
  rw [hsplit]
  refine (covariantJetNormSq_add_le (I := I) (M := M) g 2 _ _).trans ?_
  calc
    2 * (covariantJetNormSq (I := I) (M := M) g 2
          (ricciConnectionDifferenceQuadraticDerivativeCoefficient (I := I) (M := M) g gT T -
            ricciConnectionDifferenceQuadraticDerivativeCoefficient (I := I) (M := M) g gU U) +
        covariantJetNormSq (I := I) (M := M) g 2
          (RicciDeTurckLowOrder.ricciConnectionDerivativeTransposedCoefficient (I := I) (M := M) g gT T -
            RicciDeTurckLowOrder.ricciConnectionDerivativeTransposedCoefficient (I := I) (M := M) g gU U)) ≤
      2 * (x ^ 2 + y ^ 2) :=
        mul_le_mul_of_nonneg_left (add_le_add haa' hda') (by norm_num)
    _ ≤ (2 * (x + y)) ^ 2 := by
      nlinarith [sq_nonneg x, sq_nonneg y, mul_nonneg hx0 hy0]
    _ = (B R * (1 + A) * (D3 + D2 + A * D2 + N)) ^ 2 := by
      simp only [B, x, y, D, Q]
      ring

end RicciDeTurckPairing
end DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral
end
end

section

noncomputable section

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

open DifferentialGeometry.Integral.Connection
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Sobolev
  (covariantJetNormSq covariantJetNormSq_nonneg covariantJetNormSq_smul covariantJetNormSq_sum_le_sq)
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert
open DifferentialGeometry.PDE.DeTurck.RicciLinearization
open DifferentialGeometry.Analysis.Spectral.DeTurck
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Analysis.Spectral (ccTensorToHs ccTensorToHs_smul)

variable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

namespace RicciDeTurckPairing

theorem exists_lowOrderFirstDerivativeCoefficient_pairing_secondOrder_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ ρ : ℝ, ∃ B : ℝ → ℝ, 0 < ρ ∧
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B R) ∧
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
            (0 : SmoothCcTensor g 0 2)) δ),
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ ρ →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ ≤ ρ →
        ∀ (R A D2 D3 N : ℝ),
        0 ≤ R → 0 ≤ A → 0 ≤ D2 → 0 ≤ D3 → 0 ≤ N →
        covariantJetNormSq (I := I) (M := M) g 2 T ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 U ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 T ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 U ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 (T - U) ≤ D2 ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 (T - U) ≤ D3 ^ 2 →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (T - U)‖ ≤ N →
        ∀ {s : ℝ}, s ∈ Set.Icc (0 : ℝ) 1 →
      covariantJetNormSq (I := I) (M := M) g 2
          (affineLowOrderFirstDerivativeCoefficientPath (I := I) (M := M) g T hδT hδZ s -
            affineLowOrderFirstDerivativeCoefficientPath (I := I) (M := M) g U hδU hδZ s) ≤
        (B R * (1 + A) * (D3 + D2 + A * D2 + N)) ^ 2 := by
  obtain ⟨ρr, Br, hρr, hBr, hric⟩ :=
    exists_ricciConnectionDifferenceDerivativeCoefficient_pairing_secondOrder_bound
      (I := I) (M := M) hDim g
  obtain ⟨ρv, Bv, hρv, hBv, hvb⟩ :=
    exists_lieCorrectionZeroVectorBundleDerivativeCoefficient_pairing_secondOrder_bound (I := I) (M := M) hDim g
  obtain ⟨ρa, Ba, hρa, hBa, hamix⟩ :=
    exists_lieCorrectionZeroMixedConnectionDerivativeCoefficient_pairing_secondOrder_bound (I := I) (M := M) hDim g
  obtain ⟨ρq, Bq, hρq, hBq, hquad⟩ :=
    exists_lieCorrectionQuadraticFirstDerivativeCoefficient_pairing_secondOrder_bound (I := I) (M := M) hDim g
  let ρ : ℝ := min (min ρr ρv) (min ρa ρq)
  let C : ℝ → ℝ := fun R => 2 * Br R + Bv R + Ba R + Bq R
  have hρ : 0 < ρ := lt_min (lt_min hρr hρv) (lt_min hρa hρq)
  have hC : ∀ R : ℝ, 0 ≤ R → 0 ≤ C R := by
    intro R hR
    exact add_nonneg
      (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (hBr R hR))
        (hBv R hR)) (hBa R hR)) (hBq R hR)
  refine ⟨ρ, C, hρ, hC, ?_⟩
  intro T U hT hU δ hδ_le hδ0 hδT hδU hδZ hTn hUn
    R A D2 D3 N hR hA hD2 hD3 hN
    hT2 hU2 hT3 hU3 hTU2 hTU3 hTUn s hs
  have hδ_lt : δ < 1 := lt_of_le_of_lt hδ_le (by norm_num)
  let gmT : SmoothRiemannianMetric I M :=
    metricPerturbationPath (I := I) g T 0 hδT hδZ s
  let gmU : SmoothRiemannianMetric I M :=
    metricPerturbationPath (I := I) g U 0 hδU hδZ s
  let P : SmoothCcTensor g 0 2 := s • T
  let Q : SmoothCcTensor g 0 2 := s • U
  let D : ℝ := D3 + D2 + A * D2 + N
  obtain ⟨hPsymm, hPtie, hδP, hP2, hP3, hPn⟩ :=
    MetricPathCoefficient.radial_bounds g T hT hδ_lt hδT hδZ hT2 hT3 hTn hs
  obtain ⟨hQsymm, hQtie, hδQ, hQ2, hQ3, hQn⟩ :=
    MetricPathCoefficient.radial_bounds g U hU hδ_lt hδU hδZ hU2 hU3 hUn hs
  obtain ⟨hPQ2, hPQn⟩ := MetricPathCoefficient.radial_sub_bounds hs hTU2 hTUn
  have hPQ3 := MetricPathCoefficient.radial_sub_jet_le hs hTU3
  have hr : covariantJetNormSq (I := I) (M := M) g 2
      (ricciConnectionDifferenceDerivativeCoefficient (I := I) (M := M) g gmT P -
        ricciConnectionDifferenceDerivativeCoefficient (I := I) (M := M) g gmU Q) ≤
      (Br R * (1 + A) * D) ^ 2 := by
    simpa only [D] using
      hric gmT gmU P Q hPsymm hQsymm hPtie hQtie
        hδ_le hδ0 hδP hδQ hδZ
        (hPn.trans ((min_le_left _ _).trans (min_le_left _ _)))
        (hQn.trans ((min_le_left _ _).trans (min_le_left _ _)))
        R A D2 D3 N hR hA hD2 hD3 hN
        hP2 hQ2 hP3 hQ3 hPQ2 hPQ3 hPQn
  have hv : covariantJetNormSq (I := I) (M := M) g 2
      (lieCorrectionZeroVectorBundleDerivativeCoefficient (I := I) (M := M) g gmT P -
        lieCorrectionZeroVectorBundleDerivativeCoefficient (I := I) (M := M) g gmU Q) ≤
      (Bv R * (1 + A) * D) ^ 2 := by
    simpa only [D] using
      hvb gmT gmU P Q hPsymm hQsymm hPtie hQtie
        hδ_le hδ0 hδP hδQ hδZ
        (hPn.trans ((min_le_left _ _).trans (min_le_right _ _)))
        (hQn.trans ((min_le_left _ _).trans (min_le_right _ _)))
        R A D2 D3 N hR hA hD2 hD3 hN
        hP2 hQ2 hP3 hQ3 hPQ2 hPQ3 hPQn
  have ha : covariantJetNormSq (I := I) (M := M) g 2
      (lieCorrectionZeroMixedConnectionDerivativeCoefficient (I := I) (M := M) g gmT g P -
        lieCorrectionZeroMixedConnectionDerivativeCoefficient (I := I) (M := M) g gmU g Q) ≤
      (Ba R * (1 + A) * D) ^ 2 := by
    simpa only [D] using
      hamix gmT gmU P Q hPsymm hQsymm hPtie hQtie
        hδ_le hδ0 hδP hδQ hδZ
        (hPn.trans ((min_le_right _ _).trans (min_le_left _ _)))
        (hQn.trans ((min_le_right _ _).trans (min_le_left _ _)))
        R A D2 D3 N hR hA hD2 hD3 hN
        hP2 hQ2 hP3 hQ3 hPQ2 hPQ3 hPQn
  have hq : covariantJetNormSq (I := I) (M := M) g 2
      (lieCorrectionQuadraticFirstDerivativeCoefficient (I := I) (M := M) g gmT P -
        lieCorrectionQuadraticFirstDerivativeCoefficient (I := I) (M := M) g gmU Q) ≤
      (Bq R * (1 + A) * D) ^ 2 := by
    simpa only [D] using
      hquad gmT gmU P Q hPsymm hQsymm hPtie hQtie
        hδ_le hδ0 hδP hδQ hδZ
        (hPn.trans ((min_le_right _ _).trans (min_le_right _ _)))
        (hQn.trans ((min_le_right _ _).trans (min_le_right _ _)))
        R A D2 D3 N hR hA hD2 hD3 hN
        hP2 hQ2 hP3 hQ3 hPQ2 hPQ3 hPQn
  have hD : 0 ≤ D :=
    add_nonneg (add_nonneg (add_nonneg hD3 hD2) (mul_nonneg hA hD2)) hN
  have honeA : 0 ≤ 1 + A := add_nonneg (by norm_num) hA
  let XR : SmoothCcTensor g 3 2 := (-2 : ℝ) •
    (ricciConnectionDifferenceDerivativeCoefficient (I := I) (M := M) g gmT P -
      ricciConnectionDifferenceDerivativeCoefficient (I := I) (M := M) g gmU Q)
  let XV : SmoothCcTensor g 3 2 :=
    lieCorrectionZeroVectorBundleDerivativeCoefficient (I := I) (M := M) g gmT P -
      lieCorrectionZeroVectorBundleDerivativeCoefficient (I := I) (M := M) g gmU Q
  let XA : SmoothCcTensor g 3 2 :=
    lieCorrectionZeroMixedConnectionDerivativeCoefficient (I := I) (M := M) g gmT g P -
      lieCorrectionZeroMixedConnectionDerivativeCoefficient (I := I) (M := M) g gmU g Q
  let XQ : SmoothCcTensor g 3 2 :=
    lieCorrectionQuadraticFirstDerivativeCoefficient (I := I) (M := M) g gmT P -
      lieCorrectionQuadraticFirstDerivativeCoefficient (I := I) (M := M) g gmU Q
  have hXR : covariantJetNormSq g 2 XR ≤ (2 * Br R * (1 + A) * D) ^ 2 := by
    unfold XR
    rw [covariantJetNormSq_smul]
    exact (mul_le_mul_of_nonneg_left hr (sq_nonneg _)).trans_eq (by ring)
  have hsplit :
      affineLowOrderFirstDerivativeCoefficientPath (I := I) (M := M) g T hδT hδZ s -
          affineLowOrderFirstDerivativeCoefficientPath (I := I) (M := M) g U hδU hδZ s =
        XR + XV + XA + XQ := by
    simp only [affineLowOrderFirstDerivativeCoefficientPath, lowOrderFirstDerivativeCoefficientPath, gmT, gmU, P, Q, XR, XV, XA, XQ,
      ricciConnectionDifferenceDerivativeCoefficient_smul, lieCorrectionZeroVectorBundleDerivativeCoefficient_smul, lieCorrectionZeroMixedConnectionDerivativeCoefficient_smul, lieCorrectionQuadraticFirstDerivativeCoefficient_smul]
    module
  rw [hsplit]
  have hsum := covariantJetNormSq_sum_le_sq g 2 Finset.univ ![XR, XV, XA, XQ]
    ![2 * Br R * (1 + A) * D, Bv R * (1 + A) * D, Ba R * (1 + A) * D, Bq R * (1 + A) * D]
    (by
      intro i _
      fin_cases i
      · exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (hBr R hR)) honeA) hD
      · exact mul_nonneg (mul_nonneg (hBv R hR) honeA) hD
      · exact mul_nonneg (mul_nonneg (hBa R hR) honeA) hD
      · exact mul_nonneg (mul_nonneg (hBq R hR) honeA) hD)
    (by
      intro i _
      fin_cases i
      · exact hXR
      · exact hv
      · exact ha
      · exact hq)
  simpa [Fin.sum_univ_succ, C, D, add_mul, add_assoc] using hsum

theorem exists_lowOrderFirstDerivativePathIntegral_pairing_secondOrder_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ ρ : ℝ, ∃ B : ℝ → ℝ, 0 < ρ ∧
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B R) ∧
      ∀ (T U : SmoothCcTensor g 0 2)
        (hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        (hU : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g U x u v =
            ccTensorBilin (I := I) g U x v u)
        {δ : ℝ} (hδ_le : δ ≤ 1 / 3) (hδ0 : 0 ≤ δ)
        (hδT : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ)
        (hδU : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g U) δ)
        (hδZ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g
            (0 : SmoothCcTensor g 0 2)) δ),
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ ρ →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ ≤ ρ →
        ∀ (R A D2 D3 N : ℝ),
        0 ≤ R → 0 ≤ A → 0 ≤ D2 → 0 ≤ D3 → 0 ≤ N →
        covariantJetNormSq (I := I) (M := M) g 2 T ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 U ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 T ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 U ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 (T - U) ≤ D2 ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 (T - U) ≤ D3 ^ 2 →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (T - U)‖ ≤ N →
      covariantJetNormSq (I := I) (M := M) g 2
          (lowOrderFirstDerivativePathIntegral (I := I) (M := M) g T
              (lt_of_le_of_lt hδ_le (by norm_num)) hδT hδZ -
            lowOrderFirstDerivativePathIntegral (I := I) (M := M) g U
              (lt_of_le_of_lt hδ_le (by norm_num)) hδU hδZ) ≤
        (B R * (1 + A) * (D3 + D2 + A * D2 + N)) ^ 2 := by
  obtain ⟨ρ, B, hρ, hB, hpoint⟩ :=
    exists_lowOrderFirstDerivativeCoefficient_pairing_secondOrder_bound
      (I := I) (M := M) hDim g
  refine ⟨ρ, B, hρ, hB, ?_⟩
  intro T U hT hU δ hδ_le hδ0 hδT hδU hδZ hTn hUn
    R A D2 D3 N hR hA hD2 hD3 hN
    hT2 hU2 hT3 hU3 hTU2 hTU3 hTUn
  have hδ_lt : δ < 1 := lt_of_le_of_lt hδ_le (by norm_num)
  let S : Set ℝ := metricPerturbationPathDomain δ δ
  let Φ : ℝ → SmoothCcTensor g 3 2 := fun s =>
    affineLowOrderFirstDerivativeCoefficientPath (I := I) (M := M) g T hδT hδZ s -
      affineLowOrderFirstDerivativeCoefficientPath (I := I) (M := M) g U hδU hδZ s
  let D : ℝ := D3 + D2 + A * D2 + N
  have hSI : Set.uIcc (0 : ℝ) 1 ⊆ S := by
    dsimp only [S]
    rw [Set.uIcc_of_le zero_le_one]
    exact Icc_subset_metricPerturbationPathDomain hδ_lt hδ_lt
  have hjoint : JointlySmoothCcTensorFamily (I := I) g 3 2 S Φ := by
    dsimp only [S, Φ]
    exact JointlySmoothCcTensorFamily.sub (I := I) (M := M) g
      (affineLowOrderFirstDerivativeCoefficientPath_jointlySmooth (I := I) (M := M) g T hδT hδZ)
      (affineLowOrderFirstDerivativeCoefficientPath_jointlySmooth (I := I) (M := M) g U hδU hδZ)
  have hD : 0 ≤ D :=
    add_nonneg (add_nonneg (add_nonneg hD3 hD2) (mul_nonneg hA hD2)) hN
  have hBtot : 0 ≤ B R * (1 + A) * D :=
    mul_nonneg (mul_nonneg (hB R hR) (add_nonneg (by norm_num) hA)) hD
  have hpath := pathIntegralCoeffField_jetL2_le g 3 2 (Finset.range (2 + 1))
    Φ S metricPerturbationPathDomain_isOpen hSI hjoint
    (fun s hs => by
      simpa only [Φ, D, covariantJetNormSq, Nat.reduceAdd] using
        hpoint T U hT hU hδ_le hδ0 hδT hδU hδZ hTn hUn
          R A D2 D3 N hR hA hD2 hD3 hN
          hT2 hU2 hT3 hU3 hTU2 hTU3 hTUn hs)
  rw [lowOrderFirstDerivativePathIntegral_sub (I := I) (M := M)
    g T U hδ_lt hδT hδU hδZ]
  simpa only [lowOrderFirstDerivativePathIntegralDifference, Φ, S, D, covariantJetNormSq, Nat.reduceAdd] using hpath

end RicciDeTurckPairing
end DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral
end
end

section

noncomputable section

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

open DifferentialGeometry.Integral.Connection
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert
open DifferentialGeometry.PDE.DeTurck.RicciLinearization
open DifferentialGeometry.Analysis.Spectral.DeTurck
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Analysis.Sobolev
  (covariantJetNormSq iteratedCovGrad iteratedCovGrad_succ iteratedCovGrad_zero)
open DifferentialGeometry.Analysis.Spectral (operatorFieldApply ccTensorToHs)

variable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

namespace RicciDeTurckPairing

theorem exists_lowOrderFirstDerivativePathIntegral_secondOrder_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ ρ : ℝ, ∃ B : ℝ → ℝ, 0 < ρ ∧
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B R) ∧
      ∀ (T : SmoothCcTensor g 0 2)
        (hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        {δ : ℝ} (hδ_le : δ ≤ 1 / 3) (hδ0 : 0 ≤ δ)
        (hδT : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ)
        (hδZ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g
            (0 : SmoothCcTensor g 0 2)) δ)
        (R A : ℝ), 0 ≤ R → 0 ≤ A →
        covariantJetNormSq (I := I) (M := M) g 2 T ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 T ≤ A ^ 2 →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ ρ →
      covariantJetNormSq (I := I) (M := M) g 2
          (lowOrderFirstDerivativePathIntegral (I := I) (M := M) g T
            (lt_of_le_of_lt hδ_le (by norm_num)) hδT hδZ) ≤
        (B R * (1 + A)) ^ 2 := by
  obtain ⟨ρ, B, hρ, hB, hpoint⟩ :=
    exists_affineLowOrderFirstDerivativeCoefficientPath_covariantJetNormSq_two_bound (I := I) (M := M) hDim g
  refine ⟨ρ, B, hρ, hB, ?_⟩
  intro T hT δ hδ_le hδ0 hδT hδZ R A hR hA hT2 hT3 hTn
  have hδ_lt : δ < 1 := lt_of_le_of_lt hδ_le (by norm_num)
  have hSI : Set.uIcc (0 : ℝ) 1 ⊆
      metricPerturbationPathDomain δ δ := by
    rw [Set.uIcc_of_le zero_le_one]
    exact Icc_subset_metricPerturbationPathDomain hδ_lt hδ_lt
  have hpath := pathIntegralCoeffField_jetL2_le g 3 2 (Finset.range (2 + 1))
    (affineLowOrderFirstDerivativeCoefficientPath (I := I) (M := M) g T hδT hδZ)
    (metricPerturbationPathDomain δ δ)
    metricPerturbationPathDomain_isOpen hSI
    (affineLowOrderFirstDerivativeCoefficientPath_jointlySmooth (I := I) (M := M) g T hδT hδZ)
    (B := (B R * (1 + A)) ^ 2)
    (fun s hs => by
      simpa only [covariantJetNormSq, Nat.reduceAdd] using
        hpoint T hT hδ_le hδ0 hδT hδZ
          R A hR hA hT2 hT3 hTn hs)
  simpa only [lowOrderFirstDerivativePathIntegral, covariantJetNormSq, Nat.reduceAdd] using hpath

omit [SigmaCompactSpace M] in
theorem lowerScalePathIntegral_apply_decomposition
    (g : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2)
    (hT : ∀ (x : M) (u v : TangentSpace I x),
      ccTensorBilin (I := I) g T x u v =
        ccTensorBilin (I := I) g T x v u)
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) δ)
    (hδZ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g
        (0 : SmoothCcTensor g 0 2)) δ) :
    operatorFieldApply (I := I) (M := M) g 2 2
        (RicciDeTurckLowOrder.selfLowInt (I := I) (M := M)
          g g T hδ_lt hδ hδZ) T =
      operatorFieldApply (I := I) (M := M) g 2 2
          (lowOrderZeroCoefficientPathIntegral (I := I) (M := M) g T hδ_lt hδ hδZ) T +
        operatorFieldApply (I := I) (M := M) g 3 2
          (lowOrderFirstDerivativeCoefficientPathIntegral (I := I) (M := M) g T hδ_lt hδ hδZ)
          (iteratedCovGrad (I := I) g 0 2 1 T) := by
  have hSI : Set.uIcc (0 : ℝ) 1 ⊆ metricPerturbationPathDomain δ δ := by
    rw [Set.uIcc_of_le zero_le_one]
    exact Icc_subset_metricPerturbationPathDomain hδ_lt hδ_lt
  refine pathIntegralCoeffField_apply_eq_add g T T (iteratedCovGrad g 0 2 1 T)
    metricPerturbationPathDomain_isOpen hSI
    (RicciDeTurckLowOrder.selfLow_joint g g T hδ hδZ)
    (lowOrderZeroCoefficientPath_jointlySmooth g T hδ hδZ)
    (lowOrderFirstDerivativeCoefficientPath_jointlySmooth g T hδ hδZ) ?_
  intro s hs
  have h := lowerScalePathIntegrand_apply_decomposition g T hT hδ_lt hδ hδZ (s := s) hs
  rw [h, iteratedCovGrad_succ, iteratedCovGrad_zero]

omit [SigmaCompactSpace M] in
theorem lowerScalePathIntegral_apply_affine_decomposition
    (g : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2)
    (hT : ∀ (x : M) (u v : TangentSpace I x),
      ccTensorBilin (I := I) g T x u v =
        ccTensorBilin (I := I) g T x v u)
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) δ)
    (hδZ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g
        (0 : SmoothCcTensor g 0 2)) δ) :
    operatorFieldApply (I := I) (M := M) g 2 2
        (RicciDeTurckLowOrder.selfLowInt (I := I) (M := M)
          g g T hδ_lt hδ hδZ) T =
      operatorFieldApply (I := I) (M := M) g 2 2
          (affineLowOrderZeroCoefficientPathIntegral (I := I) (M := M)
            g T hT hδ_lt hδ hδZ) T +
        operatorFieldApply (I := I) (M := M) g 3 2
          (lowOrderFirstDerivativePathIntegral (I := I) (M := M)
            g T hδ_lt hδ hδZ)
          (iteratedCovGrad (I := I) g 0 2 1 T) := by
  have hSI : Set.uIcc (0 : ℝ) 1 ⊆ metricPerturbationPathDomain δ δ := by
    rw [Set.uIcc_of_le zero_le_one]
    exact Icc_subset_metricPerturbationPathDomain hδ_lt hδ_lt
  refine pathIntegralCoeffField_apply_eq_add g T T (iteratedCovGrad g 0 2 1 T)
    metricPerturbationPathDomain_isOpen hSI
    (RicciDeTurckLowOrder.selfLow_joint g g T hδ hδZ)
    (affineLowOrderZeroCoefficientPath_jointlySmooth g T hT hδ hδZ)
    (affineLowOrderFirstDerivativeCoefficientPath_jointlySmooth g T hδ hδZ) ?_
  intro s hs
  have h := lowerScalePathIntegrand_apply_affine_decomposition g T hT hδ_lt hδ hδZ (s := s) hs
  rw [h, iteratedCovGrad_succ, iteratedCovGrad_zero]

end RicciDeTurckPairing
end DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral
end
end
