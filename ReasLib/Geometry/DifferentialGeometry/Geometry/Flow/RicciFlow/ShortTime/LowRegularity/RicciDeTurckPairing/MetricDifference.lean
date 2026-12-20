/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.TensorHilbert.CovariantJet.Naturality
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Coefficients.FirstOrderLipschitzBounds
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.RicciDeTurckPairing.MetricCoefficientBounds
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.TensorHilbert.OperatorField.JetDifference

open DifferentialGeometry.Analysis.Sobolev (covariantJetNormSq_slotInsertEndoCc_add_le
  covariantJetNormSq_slotInsertEndoCc_symmRaiseEndo_le)

noncomputable section

open Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

open DifferentialGeometry.Analysis.Spectral (ccOperatorFieldComp operatorFieldComposition_sub_left operatorFieldComposition_sub_right covGrad_sub
  metricComparisonEndomorphismField metricComparisonEndomorphismField_apply inverseMetricDifferenceSlotCoefficient permCoeff
  ccTensor02Symm_eq_self)
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Connection
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert
open DifferentialGeometry.Analysis.Spectral.MetricRealization

variable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

theorem exists_slotInsertEndoCc_metricComparisonEndomorphismField_covariantJetNormSq_difference_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀0 : 0 ≤ δ₀) (hδ₀ : δ₀ < 1) :
    ∃ B : ℝ → ℝ,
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
        {δT δU : ℝ}
        (_hδT_le : δT ≤ δ₀) (_hδT0 : 0 ≤ δT)
        (_hδT : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δT)
        (_hδU_le : δU ≤ δ₀) (_hδU0 : 0 ≤ δU)
        (_hδU : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g U) δU)
        (R D2 : ℝ),
        0 ≤ R → 0 ≤ D2 →
        covariantJetNormSq (I := I) (M := M) g 2 T ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 U ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 (T - U) ≤ D2 ^ 2 →
      covariantJetNormSq (I := I) (M := M) g 2
          (slotInsertEndoCc (I := I) (M := M) g 1
              (metricComparisonEndomorphismField (I := I) (M := M) g gT) -
            slotInsertEndoCc (I := I) (M := M) g 1
              (metricComparisonEndomorphismField (I := I) (M := M) g gU)) ≤
        (B R * D2) ^ 2 := by
  obtain ⟨Bh, hBh, hbdd⟩ :=
    RicciDeTurckLowOrder.exists_metricComparisonEndomorphism_slot_one_covariantJetNormSq_two_bound
      (I := I) (M := M) g hδ₀0 hδ₀
  obtain ⟨C, hC, happ⟩ :=
    exists_covariantJetNormSq_two_operatorFieldComposition_le (I := I) (M := M) hDim g 2 2 2
  let fr : ℝ := Module.finrank ℝ E
  let Z : ℝ → ℝ := fun R => C ^ 2 * fr * (Bh R) ^ 4
  let B : ℝ → ℝ := fun R => Real.sqrt (Z R)
  have hfr : 0 ≤ fr := Nat.cast_nonneg _
  have hZ : ∀ R : ℝ, 0 ≤ Z R := by
    intro R
    dsimp only [Z]
    positivity
  refine ⟨B, fun R _ => Real.sqrt_nonneg _, ?_⟩
  intro gT gU T U hT hU hTtie hUtie
    δT δU hδT_le hδT0 hδT hδU_le hδU0 hδU
    R D2 hR hD2 hT2 hU2 hTU2
  let LT : SmoothCcTensor g 2 2 :=
    slotInsertEndoCc (I := I) (M := M) g 1
      (metricComparisonEndomorphismField (I := I) (M := M) g gT)
  let LU : SmoothCcTensor g 2 2 :=
    slotInsertEndoCc (I := I) (M := M) g 1
      (metricComparisonEndomorphismField (I := I) (M := M) g gU)
  let P : SmoothCcTensor g 2 2 :=
    slotInsertEndoCc (I := I) (M := M) g 1
      (symmRaiseEndo (I := I) (M := M) g (T - U))
  let X : SmoothCcTensor g 2 2 :=
    ccOperatorFieldComp (I := I) (M := M) g 2 2 2 P LT
  let Y : SmoothCcTensor g 2 2 :=
    ccOperatorFieldComp (I := I) (M := M) g 2 2 2 LU X
  have hLT2 :
      covariantJetNormSq (I := I) (M := M) g 2 LT ≤ (Bh R) ^ 2 := by
    simpa only [LT] using
      hbdd gT T hT hTtie hδT_le hδT0 hδT R hR hT2
  have hLU2 :
      covariantJetNormSq (I := I) (M := M) g 2 LU ≤ (Bh R) ^ 2 := by
    simpa only [LU] using
      hbdd gU U hU hUtie hδU_le hδU0 hδU R hR hU2
  have hP2 :
      covariantJetNormSq (I := I) (M := M) g 2 P ≤ fr * D2 ^ 2 := by
    calc
      covariantJetNormSq (I := I) (M := M) g 2 P ≤
          fr * covariantJetNormSq (I := I) (M := M) g 2 (T - U) := by
        simpa only [P, fr, pow_one] using
          covariantJetNormSq_slotInsertEndoCc_symmRaiseEndo_le g 1 2 (T - U)
      _ ≤ fr * D2 ^ 2 :=
        mul_le_mul_of_nonneg_left hTU2 hfr
  have hX2 :
      covariantJetNormSq (I := I) (M := M) g 2 X ≤
        C * (fr * D2 ^ 2) * (Bh R) ^ 2 := by
    calc
      covariantJetNormSq (I := I) (M := M) g 2 X ≤
          C * covariantJetNormSq (I := I) (M := M) g 2 P *
            covariantJetNormSq (I := I) (M := M) g 2 LT := by
        simpa only [X] using happ P LT
      _ ≤ C * (fr * D2 ^ 2) *
            covariantJetNormSq (I := I) (M := M) g 2 LT := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hP2 hC)
          (covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g LT)
      _ ≤ C * (fr * D2 ^ 2) * (Bh R) ^ 2 := by
        exact mul_le_mul_of_nonneg_left hLT2
          (mul_nonneg hC (mul_nonneg hfr (sq_nonneg D2)))
  have hY2 :
      covariantJetNormSq (I := I) (M := M) g 2 Y ≤
        Z R * D2 ^ 2 := by
    calc
      covariantJetNormSq (I := I) (M := M) g 2 Y ≤
          C * covariantJetNormSq (I := I) (M := M) g 2 LU *
            covariantJetNormSq (I := I) (M := M) g 2 X := by
        simpa only [Y] using happ LU X
      _ ≤ C * (Bh R) ^ 2 *
            covariantJetNormSq (I := I) (M := M) g 2 X := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hLU2 hC)
          (covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g X)
      _ ≤ C * (Bh R) ^ 2 *
            (C * (fr * D2 ^ 2) * (Bh R) ^ 2) := by
        exact mul_le_mul_of_nonneg_left hX2
          (mul_nonneg hC (sq_nonneg (Bh R)))
      _ = Z R * D2 ^ 2 := by
        simp only [Z]
        ring
  rw [slotInsertEndoCc_metricComparison_sub 1 g gT gU T U hTtie hUtie,
    covariantJetNormSq_neg (I := I) (M := M) g 2]
  calc
    covariantJetNormSq (I := I) (M := M) g 2
        (ccOperatorFieldComp (I := I) (M := M) g 2 2 2
          (slotInsertEndoCc (I := I) (M := M) g 1
            (metricComparisonEndomorphismField (I := I) (M := M) g gU))
          (ccOperatorFieldComp (I := I) (M := M) g 2 2 2
            (slotInsertEndoCc (I := I) (M := M) g 1
              (symmRaiseEndo (I := I) (M := M) g (T - U)))
            (slotInsertEndoCc (I := I) (M := M) g 1
              (metricComparisonEndomorphismField (I := I) (M := M) g gT)))) =
      covariantJetNormSq (I := I) (M := M) g 2 Y := rfl
    _ ≤ Z R * D2 ^ 2 := hY2
    _ = (B R * D2) ^ 2 := by
      rw [mul_pow, show (B R) ^ 2 = Z R by
        simpa only [B] using Real.sq_sqrt (hZ R)]

private theorem exists_connectionDifferenceLowOrderOperator_covariantJetNormSq_tame_difference_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀0 : 0 ≤ δ₀) (hδ₀ : δ₀ < 1) :
    ∃ B : ℝ → ℝ,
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
        {δT δU : ℝ}
        (_hδT_le : δT ≤ δ₀) (_hδT0 : 0 ≤ δT)
        (_hδT : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δT)
        (_hδU_le : δU ≤ δ₀) (_hδU0 : 0 ≤ δU)
        (_hδU : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g U) δU)
        (R A D2 D3 : ℝ),
        0 ≤ R → 0 ≤ A → 0 ≤ D2 → 0 ≤ D3 →
        covariantJetNormSq (I := I) (M := M) g 2 T ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 U ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 T ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 U ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 (T - U) ≤ D2 ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 (T - U) ≤ D3 ^ 2 →
      covariantJetNormSq (I := I) (M := M) g 3
          (RicciDeTurckLowOrder.connectionDifferenceLowOrderOperator (I := I) (M := M) g gT -
            RicciDeTurckLowOrder.connectionDifferenceLowOrderOperator (I := I) (M := M) g gU) ≤
        (B R * (D3 + D2 + A * D2)) ^ 2 := by
  obtain ⟨BF, hBF, hfull⟩ :=
    exists_inverseMetricDifferenceSlotCoefficient_covariantJetNormSq_tame_difference_bound (I := I) (M := M) hDim g hδ₀0 hδ₀
  refine ⟨fun R => (3 / 2 * Real.sqrt 3) * BF R,
    fun R hR => mul_nonneg (by positivity) (hBF R hR), ?_⟩
  intro gT gU T U hT hU hTtie hUtie
    δT δU hδT_le hδT0 hδT hδU_le hδU0 hδU
    R A D2 D3 hR hA hD2 hD3 hT2 hU2 hT3 hU3 hTU2 hTU3
  have hd := hfull gT gU T U hT hU hTtie hUtie
    hδT_le hδT0 hδT hδU_le hδU0 hδU
    R A D2 D3 hR hA hD2 hD3 hT2 hU2 hT3 hU3 hTU2 hTU3
  have hs := covariantJetNormSq_slotInsertEndoCc_metricComparison_sub_le g gT gU 1 3 hd
  rw [hDim, pow_one, Nat.cast_ofNat] at hs
  rw [RicciDeTurckLowOrder.connectionDifferenceLowOrderOperator,
    RicciDeTurckLowOrder.connectionDifferenceLowOrderOperator,
    ← operatorFieldComposition_sub_right, ← operatorFieldComposition_sub_left]
  refine (RicciDeTurckLowOrder.covariantJetNormSq_connectionDifferenceKernel_le g 3 _).trans
    ((mul_le_mul_of_nonneg_left hs (by norm_num : (0 : ℝ) ≤ 9 / 4)).trans_eq ?_)
  ring

theorem exists_ricciConnectionDerivativeCoefficient_covariantJetNormSq_tame_difference_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀0 : 0 ≤ δ₀) (hδ₀ : δ₀ < 1) :
    ∃ B : ℝ → ℝ,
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
        {δT δU : ℝ}
        (_hδT_le : δT ≤ δ₀) (_hδT0 : 0 ≤ δT)
        (_hδT : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δT)
        (_hδU_le : δU ≤ δ₀) (_hδU0 : 0 ≤ δU)
        (_hδU : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g U) δU)
        (R A D2 D3 : ℝ),
        0 ≤ R → 0 ≤ A → 0 ≤ D2 → 0 ≤ D3 →
        covariantJetNormSq (I := I) (M := M) g 2 T ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 U ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 T ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 U ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 (T - U) ≤ D2 ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 (T - U) ≤ D3 ^ 2 →
      covariantJetNormSq (I := I) (M := M) g 2
          (RicciDeTurckLowOrder.ricciConnectionDerivativeCoefficient (I := I) (M := M) g gT -
            RicciDeTurckLowOrder.ricciConnectionDerivativeCoefficient (I := I) (M := M) g gU) ≤
        (B R * (D3 + D2 + A * D2)) ^ 2 := by
  obtain ⟨BC, hBC, hconn⟩ :=
    exists_connectionDifferenceLowOrderOperator_covariantJetNormSq_tame_difference_bound (I := I) (M := M) hDim g hδ₀0 hδ₀
  obtain ⟨Ca, hCa, happ⟩ :=
    exists_covariantJetNormSq_two_operatorFieldComposition_le (I := I) (M := M) hDim g 3 4 4
  let P : SmoothCcTensor g 4 4 :=
    permCoeff (I := I) (M := M) g RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeCyclicPermutation
  let L : ℝ := Ca * covariantJetNormSq (I := I) (M := M) g 2 P
  let C : ℝ := Real.sqrt L
  let B : ℝ → ℝ := fun R => C * BC R
  have hL : 0 ≤ L :=
    mul_nonneg hCa (covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g P)
  have hC : 0 ≤ C := Real.sqrt_nonneg _
  have hCsq : C ^ 2 = L := by
    simpa only [C] using Real.sq_sqrt hL
  refine ⟨B, fun R hR => mul_nonneg hC (hBC R hR), ?_⟩
  intro gT gU T U hT hU hTtie hUtie
    δT δU hδT_le hδT0 hδT hδU_le hδU0 hδU
    R A D2 D3 hR hA hD2 hD3 hT2 hU2 hT3 hU3 hTU2 hTU3
  let D : SmoothCcTensor g 3 3 :=
    RicciDeTurckLowOrder.connectionDifferenceLowOrderOperator (I := I) (M := M) g gT -
      RicciDeTurckLowOrder.connectionDifferenceLowOrderOperator (I := I) (M := M) g gU
  let G : SmoothCcTensor g 3 4 :=
    covGrad (I := I) (M := M) g 3 3 D
  let Q : ℝ := D3 + D2 + A * D2
  have hconn' :
      covariantJetNormSq (I := I) (M := M) g 3 D ≤
        (BC R * Q) ^ 2 := by
    simpa only [D, Q] using
      hconn gT gU T U hT hU hTtie hUtie
        hδT_le hδT0 hδT hδU_le hδU0 hδU
        R A D2 D3 hR hA hD2 hD3 hT2 hU2 hT3 hU3 hTU2 hTU3
  have hG :
      covariantJetNormSq (I := I) (M := M) g 2 G ≤
        (BC R * Q) ^ 2 :=
    (covariantJetNormSq_two_covGrad_le_three (I := I) (M := M) g D).trans hconn'
  have heq :
      RicciDeTurckLowOrder.ricciConnectionDerivativeCoefficient (I := I) (M := M) g gT -
          RicciDeTurckLowOrder.ricciConnectionDerivativeCoefficient (I := I) (M := M) g gU =
        ccOperatorFieldComp (I := I) (M := M) g 3 4 4 P G := by
    change
      ccOperatorFieldComp (I := I) (M := M) g 3 4 4 P
          (covGrad (I := I) (M := M) g 3 3
            (RicciDeTurckLowOrder.connectionDifferenceLowOrderOperator (I := I) (M := M) g gT)) -
        ccOperatorFieldComp (I := I) (M := M) g 3 4 4 P
          (covGrad (I := I) (M := M) g 3 3
            (RicciDeTurckLowOrder.connectionDifferenceLowOrderOperator (I := I) (M := M) g gU)) =
        ccOperatorFieldComp (I := I) (M := M) g 3 4 4 P G
    rw [← operatorFieldComposition_sub_right, ← covGrad_sub]
  rw [heq]
  calc
    covariantJetNormSq (I := I) (M := M) g 2
        (ccOperatorFieldComp (I := I) (M := M) g 3 4 4 P G) ≤
      Ca * covariantJetNormSq (I := I) (M := M) g 2 P *
        covariantJetNormSq (I := I) (M := M) g 2 G :=
      happ P G
    _ ≤ L * (BC R * Q) ^ 2 := by
      simpa only [L] using
        mul_le_mul_of_nonneg_left hG
          (mul_nonneg hCa
            (covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g P))
    _ = (B R * Q) ^ 2 := by
      simp only [B]
      rw [mul_pow, ← hCsq]
      ring

end DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

end
