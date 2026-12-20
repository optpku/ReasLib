/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.RicciDeTurckPairing.BackgroundDifferenceFirstDerivativePairingBounds
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Coefficients.SecondOrderLipschitzBounds
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.RicciDeTurckPairing.BackgroundLieCorrectionBounds
open DifferentialGeometry.Analysis.Spectral
  (cometricDoublePairTraceCoefficient pairTracePermutation reindexedPureTrace)

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

open DifferentialGeometry.TensorMetric (riemannianFiberNormSq)
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.Connection
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert
open DifferentialGeometry.PDE.DeTurck.RicciLinearization
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open LieCorrectionZeroFiberOperators

variable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

omit [NeZero (Module.finrank ℝ E)] in
private theorem covariantJetNormSq_two_slotInsert_symmRaiseEndo_eq
    (g : SmoothRiemannianMetric I M) (D : SmoothCcTensor g 0 2)
    (hD : ccTensor02Symm (I := I) (M := M) g D = D) :
    covariantJetNormSq (I := I) (M := M) g 2
        (slotInsertEndoCc (I := I) (M := M) g 0
          (symmRaiseEndo (I := I) (M := M) g D)) =
      covariantJetNormSq (I := I) (M := M) g 2 D := by
  rw [insert_symmRaise_eq (I := I) (M := M) g D]
  calc
    covariantJetNormSq (I := I) (M := M) g 2
        (cometricRaiseSlot0Field (I := I) (M := M) g 0
          (domDomCongrSection (I := I) g
            (Equiv.swap (0 : Fin 2) 1)
            (ccTensor02Symm (I := I) (M := M) g D))) =
      covariantJetNormSq (I := I) (M := M) g 2
        (domDomCongrSection (I := I) g
          (Equiv.swap (0 : Fin 2) 1)
          (ccTensor02Symm (I := I) (M := M) g D)) := by
        unfold covariantJetNormSq
        apply Finset.sum_congr rfl
        intro q _
        rw [norm_iteratedCovGrad_cometricRaiseSlot0Field_eq
          (I := I) (M := M) g 0
          (domDomCongrSection (I := I) g
            (Equiv.swap (0 : Fin 2) 1)
            (ccTensor02Symm (I := I) (M := M) g D)) q]
    _ = covariantJetNormSq (I := I) (M := M) g 2
          (ccTensor02Symm (I := I) (M := M) g D) :=
      covariantJetNormSq_domDomCongrSection (m := 2) (I := I) (M := M) g
        (Equiv.swap (0 : Fin 2) 1)
        (ccTensor02Symm (I := I) (M := M) g D)
    _ = covariantJetNormSq (I := I) (M := M) g 2 D := by rw [hD]

omit [NeZero (Module.finrank ℝ E)] in
private theorem metricComparisonEndomorphism_third_slot_difference_covariantJetNormSq_two_le
    (g gT gU : SmoothRiemannianMetric I M)
    (T U : SmoothCcTensor g 0 2)
    (hT : ∀ (x : M) (u v : TangentSpace I x),
      ccTensorBilin (I := I) g T x u v =
        ccTensorBilin (I := I) g T x v u)
    (hU : ∀ (x : M) (u v : TangentSpace I x),
      ccTensorBilin (I := I) g U x u v =
        ccTensorBilin (I := I) g U x v u)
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
  have hsymm : ccTensor02Symm (I := I) (M := M) g (T - U) = T - U := by
    have hTs := ccTensor02Symm_eq_self (I := I) (M := M) g T hT
    have hUs := ccTensor02Symm_eq_self (I := I) (M := M) g U hU
    change ccTensor02Symm (I := I) (M := M) g T = T at hTs
    change ccTensor02Symm (I := I) (M := M) g U = U at hUs
    change ccTensor02Symm (I := I) (M := M) g (T - U) = T - U
    rw [ccTensor02Symm_sub, hTs, hUs]
  rw [← slotInsertEndoCc_sub,
    DifferentialGeometry.Analysis.Sobolev.metricComparisonEndomorphismField_sub_reverse
      g gT gU T U hTtie hUtie]
  calc
    covariantJetNormSq (I := I) (M := M) g 2
        (slotInsertEndoCc (I := I) (M := M) g 3
          (symmRaiseEndo (I := I) (M := M) g (T - U))) ≤
      (Module.finrank ℝ E : ℝ) ^ 3 *
        covariantJetNormSq (I := I) (M := M) g 2
          (slotInsertEndoCc (I := I) (M := M) g 0
            (symmRaiseEndo (I := I) (M := M) g (T - U))) :=
      DifferentialGeometry.Analysis.Sobolev.covariantJetNormSq_slotInsertEndoCc_le g 3 2
        (symmRaiseEndo (I := I) (M := M) g (T - U))
    _ = (Module.finrank ℝ E : ℝ) ^ 3 *
        covariantJetNormSq (I := I) (M := M) g 2 (T - U) := by
      rw [covariantJetNormSq_two_slotInsert_symmRaiseEndo_eq (I := I) (M := M) g (T - U) hsymm]

omit [NeZero (Module.finrank ℝ E)] in
private theorem exists_metricComparisonEndomorphism_third_slot_covariantJetNormSq_two_bound
    (g : SmoothRiemannianMetric I M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (gm : SmoothRiemannianMetric I M)
        (P : SmoothCcTensor g 0 2)
        (_hP : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g P x u v =
            ccTensorBilin (I := I) g P x v u)
        (_htie : ∀ (x : M) (u v : TangentSpace I x),
          gm.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g P x u v)
        (R : ℝ), 0 ≤ R →
        covariantJetNormSq (I := I) (M := M) g 2 P ≤ R ^ 2 →
      covariantJetNormSq (I := I) (M := M) g 2
          (slotInsertEndoCc (I := I) (M := M) g 3
            (metricComparisonEndomorphismField (I := I) (M := M) gm g)) ≤
        (C * (1 + R)) ^ 2 := by
  let A0 : SmoothCcTensor g 4 4 :=
    slotInsertEndoCc (I := I) (M := M) g 3
      (metricComparisonEndomorphismField (I := I) (M := M) g g)
  let J0 : ℝ := covariantJetNormSq (I := I) (M := M) g 2 A0
  let fr : ℝ := Module.finrank ℝ E
  let Z : ℝ := 2 * (fr ^ 3 + J0)
  let C : ℝ := Real.sqrt Z
  have hJ0 : 0 ≤ J0 := covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g A0
  have hZ : 0 ≤ Z := by
    dsimp only [Z]
    exact mul_nonneg (by norm_num)
      (add_nonneg (by positivity) hJ0)
  refine ⟨C, Real.sqrt_nonneg _, ?_⟩
  intro gm P hP htie R hR hP2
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
  let A : SmoothCcTensor g 4 4 :=
    slotInsertEndoCc (I := I) (M := M) g 3
      (metricComparisonEndomorphismField (I := I) (M := M) gm g)
  have hpair : covariantJetNormSq (I := I) (M := M) g 2 (A - A0) ≤
      fr ^ 3 * covariantJetNormSq (I := I) (M := M) g 2 P := by
    simpa only [A, A0, fr, sub_zero] using
      metricComparisonEndomorphism_third_slot_difference_covariantJetNormSq_two_le (I := I) (M := M) g gm g P
        (0 : SmoothCcTensor g 0 2) hP hzero htie hzeroTie
  have hpairR : covariantJetNormSq (I := I) (M := M) g 2 (A - A0) ≤
      fr ^ 3 * R ^ 2 :=
    hpair.trans (mul_le_mul_of_nonneg_left hP2 (by positivity))
  have hRdom : R ^ 2 ≤ (1 + R) ^ 2 := by nlinarith
  have hone : (1 : ℝ) ≤ (1 + R) ^ 2 := by
    nlinarith [sq_nonneg R]
  have hdom : 2 * (fr ^ 3 * R ^ 2 + J0) ≤
      Z * (1 + R) ^ 2 := by
    calc
      2 * (fr ^ 3 * R ^ 2 + J0) ≤
          2 * (fr ^ 3 * (1 + R) ^ 2 + J0 * (1 + R) ^ 2) :=
        mul_le_mul_of_nonneg_left
          (add_le_add
            (mul_le_mul_of_nonneg_left hRdom (by positivity))
            (by simpa only [mul_one] using
              mul_le_mul_of_nonneg_left hone hJ0))
          (by norm_num)
      _ = Z * (1 + R) ^ 2 := by
        simp only [Z]
        ring
  have hCsq : C ^ 2 = Z := by
    simpa only [C] using Real.sq_sqrt hZ
  have hAeq : A = (A - A0) + A0 := by module
  change covariantJetNormSq (I := I) (M := M) g 2 A ≤ (C * (1 + R)) ^ 2
  rw [hAeq]
  calc
    covariantJetNormSq (I := I) (M := M) g 2 ((A - A0) + A0) ≤
        2 * (covariantJetNormSq (I := I) (M := M) g 2 (A - A0) +
          covariantJetNormSq (I := I) (M := M) g 2 A0) :=
      covariantJetNormSq_add_le (I := I) (M := M) g 2 (A - A0) A0
    _ ≤ 2 * (fr ^ 3 * R ^ 2 + J0) :=
      mul_le_mul_of_nonneg_left
        (add_le_add hpairR le_rfl) (by norm_num)
    _ ≤ Z * (1 + R) ^ 2 := hdom
    _ = (C * (1 + R)) ^ 2 := by
      rw [mul_pow, hCsq]

omit [NeZero (Module.finrank ℝ E)] in
private theorem exists_deTurckLieBackgroundDifferenceLoweredCoefficient_difference_raw_bound
    (hDim : Module.finrank ℝ E = 3)
    (g g_bg : SmoothRiemannianMetric I M) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ gT gU : SmoothRiemannianMetric I M,
      covariantJetNormSq (I := I) (M := M) g 1
          (deTurckLieBackgroundDifferenceLoweredCoefficient (I := I) (M := M) g gT g_bg -
            deTurckLieBackgroundDifferenceLoweredCoefficient (I := I) (M := M) g gU g_bg) ≤
        4 * K *
            covariantJetNormSq (I := I) (M := M) g 2
              (deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g g_bg) *
            covariantJetNormSq (I := I) (M := M) g 1
              (metricLoweredConnectionDifferenceCoefficient (I := I) g gT -
                metricLoweredConnectionDifferenceCoefficient (I := I) g gU) +
          6 * K *
            covariantJetNormSq (I := I) (M := M) g 2
              (metricLoweredConnectionDifferenceCoefficient (I := I) g g_bg) *
            covariantJetNormSq (I := I) (M := M) g 1
              (deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g gT -
                deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g gU) := by
  obtain ⟨K, hK, h21, h12⟩ :=
    exists_mixed_operatorFieldComposition_jet_bound hDim g 0 3 4 (Or.inl rfl)
  refine ⟨K, hK, ?_⟩
  intro gT gU
  let X1 : SmoothCcTensor g 0 4 :=
    domDomCongrSection (I := I) g (deTurckLieBackgroundDifferencePermutations 0)
      (ccOperatorFieldComp (I := I) (M := M) g 0 3 4
        (deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g g_bg)
        (metricLoweredConnectionDifferenceCoefficient (I := I) g gT -
          metricLoweredConnectionDifferenceCoefficient (I := I) g gU))
  let X2 : SmoothCcTensor g 0 4 :=
    domDomCongrSection (I := I) g (deTurckLieBackgroundDifferencePermutations 1)
      (ccOperatorFieldComp (I := I) (M := M) g 0 3 4
        (deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g gT -
          deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g gU)
        (metricLoweredConnectionDifferenceCoefficient (I := I) g g_bg))
  let X3 : SmoothCcTensor g 0 4 :=
    domDomCongrSection (I := I) g (deTurckLieBackgroundDifferencePermutations 2)
      (ccOperatorFieldComp (I := I) (M := M) g 0 3 4
        (deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g gT -
          deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g gU)
        (metricLoweredConnectionDifferenceCoefficient (I := I) g g_bg))
  have hX1 : covariantJetNormSq (I := I) (M := M) g 1 X1 ≤
      K * covariantJetNormSq (I := I) (M := M) g 2
          (deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g g_bg) *
        covariantJetNormSq (I := I) (M := M) g 1
          (metricLoweredConnectionDifferenceCoefficient (I := I) g gT -
            metricLoweredConnectionDifferenceCoefficient (I := I) g gU) := by
    dsimp only [X1]
    rw [covariantJetNormSq_domDomCongrSection]
    exact h21 _ _
  have hX2 : covariantJetNormSq (I := I) (M := M) g 1 X2 ≤
      K * covariantJetNormSq (I := I) (M := M) g 1
          (deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g gT -
            deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g gU) *
        covariantJetNormSq (I := I) (M := M) g 2
          (metricLoweredConnectionDifferenceCoefficient (I := I) g g_bg) := by
    dsimp only [X2]
    rw [covariantJetNormSq_domDomCongrSection]
    exact h12 _ _
  have hX3 : covariantJetNormSq (I := I) (M := M) g 1 X3 ≤
      K * covariantJetNormSq (I := I) (M := M) g 1
          (deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g gT -
            deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g gU) *
        covariantJetNormSq (I := I) (M := M) g 2
          (metricLoweredConnectionDifferenceCoefficient (I := I) g g_bg) := by
    dsimp only [X3]
    rw [covariantJetNormSq_domDomCongrSection]
    exact h12 _ _
  have h12sum := covariantJetNormSq_add_le (I := I) (M := M) g 1
    ((-1 : ℝ) • X1) X2
  have h123sum := covariantJetNormSq_add_le (I := I) (M := M) g 1
    ((-1 : ℝ) • X1 + X2) X3
  have hneg : covariantJetNormSq (I := I) (M := M) g 1 ((-1 : ℝ) • X1) =
      covariantJetNormSq (I := I) (M := M) g 1 X1 := by
    rw [covariantJetNormSq_smul]
    norm_num
  have hsum : covariantJetNormSq (I := I) (M := M) g 1
      (((-1 : ℝ) • X1 + X2) + X3) ≤
        4 * covariantJetNormSq (I := I) (M := M) g 1 X1 +
          4 * covariantJetNormSq (I := I) (M := M) g 1 X2 +
          2 * covariantJetNormSq (I := I) (M := M) g 1 X3 := by
    rw [hneg] at h12sum
    nlinarith
  rw [deTurckLieBackgroundDifferenceLoweredCoefficient_sub (I := I) (M := M) g gT gU g_bg]
  change covariantJetNormSq (I := I) (M := M) g 1
      (((-1 : ℝ) • X1 + X2) + X3) ≤ _
  nlinarith [hsum, hX1, hX2, hX3]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] in
private theorem connectionDifferenceLoweredCc_sub_eq_metricLoweredConnectionDifference_sub
    (g gT gU : SmoothRiemannianMetric I M) :
    metricLoweredConnectionDifferenceCoefficient (I := I) g gT - metricLoweredConnectionDifferenceCoefficient (I := I) g gU =
      metricLoweredConnectionDifference (I := I) (M := M) g gT g - metricLoweredConnectionDifference (I := I) (M := M) g gU g := by
  simp only [metricLoweredConnectionDifference_eq_sub]
  module

private lemma sq_add_sq_le_sum_sq
    (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x ^ 2 + y ^ 2 ≤ (x + y) ^ 2 := by
  nlinarith only [mul_nonneg hx hy]

private lemma low_order_pairing_envelope_eq
    (k0 k1 w0 w1 s0 s1 A D : ℝ) :
    k0 * (w0 * D + w1 * A * D) + k1 * (s0 * D + s1 * A * D) =
      (k0 * w0 + k1 * s0) * D + (k0 * w1 + k1 * s1) * A * D := by
  ring

private lemma neg_smul_sub {V : Type*} [AddCommGroup V] [Module ℝ V]
    (X Y : V) :
    (-1 : ℝ) • X - (-1 : ℝ) • Y = (-1 : ℝ) • (X - Y) := by
  module

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
    [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
    [BoundarylessManifold I M] in
private theorem operatorFieldComposition_sub_apply_bilinear
    (g : SmoothRiemannianMetric I M)
    (PT PU : SmoothCcTensor g 6 2) (XT XU : SmoothCcTensor g 2 6) :
    ccOperatorFieldComp (I := I) (M := M) g 2 6 2 PT XT -
        ccOperatorFieldComp (I := I) (M := M) g 2 6 2 PU XU =
      ccOperatorFieldComp (I := I) (M := M) g 2 6 2 PU (XT - XU) +
        ccOperatorFieldComp (I := I) (M := M) g 2 6 2 (PT - PU) XT := by
  rw [operatorFieldComposition_sub_right, operatorFieldComposition_sub_left]
  module

private lemma pairing_product_bound_split
    (C Pb fr Bc Cp N Bt D : ℝ) :
    2 * (C * Pb ^ 2 * (fr * Bc * D) ^ 2 +
        C * (Cp * N) ^ 2 * (fr * Bt) ^ 2) =
      (2 * C * Pb ^ 2 * (fr * Bc) ^ 2) * D ^ 2 +
        (2 * C * Cp ^ 2 * (fr * Bt) ^ 2) * N ^ 2 := by
  ring

private theorem exists_deTurckLieBackgroundDifferenceLoweredCoefficient_difference_first_order_bound
    (hDim : Module.finrank ℝ E = 3)
    (g g_bg : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀0 : 0 ≤ δ₀) (hδ₀ : δ₀ < 1) :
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
        {δT δU : ℝ}
        (_hδT_le : δT ≤ δ₀) (_hδT0 : 0 ≤ δT)
        (_hδT : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δT)
        (_hδU_le : δU ≤ δ₀) (_hδU0 : 0 ≤ δU)
        (_hδU : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g U) δU)
        (R A D2 : ℝ),
        0 ≤ R → 0 ≤ A → 0 ≤ D2 →
        covariantJetNormSq (I := I) (M := M) g 2 U ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 T ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 (T - U) ≤ D2 ^ 2 →
      covariantJetNormSq (I := I) (M := M) g 1
          (deTurckLieBackgroundDifferenceLoweredCoefficient (I := I) (M := M) g gT g_bg -
            deTurckLieBackgroundDifferenceLoweredCoefficient (I := I) (M := M) g gU g_bg) ≤
        (B0 R * D2 + B1 R * A * D2) ^ 2 := by
  obtain ⟨K, hK, hraw⟩ :=
    exists_deTurckLieBackgroundDifferenceLoweredCoefficient_difference_raw_bound (I := I) (M := M) hDim g g_bg
  obtain ⟨W0, W1, hW0, hW1, hw⟩ :=
    exists_metricLoweredConnectionDifference_covariantJetNormSq_one_sub_bound (I := I) (M := M) hDim g hδ₀0 hδ₀
  obtain ⟨S0, S1, hS0, hS1, hs⟩ :=
    connSec_pair_h1 (I := I) (M := M) hDim g hδ₀0 hδ₀
  let JA : ℝ := covariantJetNormSq (I := I) (M := M) g 2
    (deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g g_bg)
  let JC : ℝ := covariantJetNormSq (I := I) (M := M) g 2
    (metricLoweredConnectionDifferenceCoefficient (I := I) g g_bg)
  let fr : ℝ := Module.finrank ℝ E
  let Q0 : ℝ := 4 * K * JA
  let Q1 : ℝ := 6 * K * JC * fr ^ 2
  let K0 : ℝ := Real.sqrt Q0
  let K1 : ℝ := Real.sqrt Q1
  let B0 : ℝ → ℝ := fun R => K0 * W0 R + K1 * S0 R
  let B1 : ℝ → ℝ := fun R => K0 * W1 R + K1 * S1 R
  have hJA : 0 ≤ JA := covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g _
  have hJC : 0 ≤ JC := covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g _
  have hQ0 : 0 ≤ Q0 := by
    dsimp only [Q0]
    exact mul_nonneg (mul_nonneg (by norm_num) hK) hJA
  have hQ1 : 0 ≤ Q1 := by
    dsimp only [Q1]
    exact mul_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) hK) hJC) (sq_nonneg fr)
  have hK0 : 0 ≤ K0 := Real.sqrt_nonneg _
  have hK1 : 0 ≤ K1 := Real.sqrt_nonneg _
  have hK0sq : K0 ^ 2 = Q0 := by
    simpa only [K0] using Real.sq_sqrt hQ0
  have hK1sq : K1 ^ 2 = Q1 := by
    simpa only [K1] using Real.sq_sqrt hQ1
  refine ⟨B0, B1, ?_, ?_, ?_⟩
  · intro R hR
    dsimp only [B0]
    exact add_nonneg (mul_nonneg hK0 (hW0 R hR))
      (mul_nonneg hK1 (hS0 R hR))
  · intro R hR
    dsimp only [B1]
    exact add_nonneg (mul_nonneg hK0 (hW1 R hR))
      (mul_nonneg hK1 (hS1 R hR))
  · intro gT gU T U hT hU hTtie hUtie
      δT δU hδT_le hδT0 hδT hδU_le hδU0 hδU
      R A D2 hR hA hD2 hU2 hT3 hTU2
    let X : ℝ := W0 R * D2 + W1 R * A * D2
    let Y : ℝ := S0 R * D2 + S1 R * A * D2
    have hX : 0 ≤ X := by
      dsimp only [X]
      exact add_nonneg
        (mul_nonneg (hW0 R hR) hD2)
        (mul_nonneg (mul_nonneg (hW1 R hR) hA) hD2)
    have hY : 0 ≤ Y := by
      dsimp only [Y]
      exact add_nonneg
        (mul_nonneg (hS0 R hR) hD2)
        (mul_nonneg (mul_nonneg (hS1 R hR) hA) hD2)
    have hlow : covariantJetNormSq (I := I) (M := M) g 1
        (metricLoweredConnectionDifferenceCoefficient (I := I) g gT -
          metricLoweredConnectionDifferenceCoefficient (I := I) g gU) ≤ X ^ 2 := by
      calc
        covariantJetNormSq (I := I) (M := M) g 1
            (metricLoweredConnectionDifferenceCoefficient (I := I) g gT -
              metricLoweredConnectionDifferenceCoefficient (I := I) g gU) =
          covariantJetNormSq (I := I) (M := M) g 1
            (metricLoweredConnectionDifference (I := I) (M := M) g gT g -
              metricLoweredConnectionDifference (I := I) (M := M) g gU g) := by
          rw [connectionDifferenceLoweredCc_sub_eq_metricLoweredConnectionDifference_sub (I := I) (M := M) g gT gU]
        _ ≤ X ^ 2 := by
          simpa only [X] using
            hw gT gU g T U hT hU hTtie hUtie
              hδT_le hδT0 hδT hδU_le hδU0 hδU
              R A D2 hR hA hD2 hU2 hT3 hTU2
    have hsec : covariantJetNormSq (I := I) (M := M) g 1
        (connectionDifferenceSection (I := I) gT g -
          connectionDifferenceSection (I := I) gU g) ≤ Y ^ 2 := by
      simpa only [Y] using
        hs gT gU T U hT hU hTtie hUtie
          hδT_le hδT0 hδT hδU_le hδU0 hδU
          R A D2 hR hA hD2 hU2 hT3 hTU2
    have harm : covariantJetNormSq (I := I) (M := M) g 1
        (deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g gT -
          deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g gU) ≤
        fr ^ 2 * Y ^ 2 :=
      (deTurckLieCovariantDerivativeSecondOrderCoefficient_difference_covariantJetNormSq_le g gT gU 1).trans
        (mul_le_mul_of_nonneg_left hsec (sq_nonneg fr))
    have hout := hraw gT gU
    have hpart0 : Q0 * covariantJetNormSq (I := I) (M := M) g 1
        (metricLoweredConnectionDifferenceCoefficient (I := I) g gT -
          metricLoweredConnectionDifferenceCoefficient (I := I) g gU) ≤ Q0 * X ^ 2 :=
      mul_le_mul_of_nonneg_left hlow hQ0
    have hbase1 : 0 ≤ 6 * K * JC :=
      mul_nonneg (mul_nonneg (by norm_num) hK) hJC
    have hpart1 : (6 * K * JC) *
        covariantJetNormSq (I := I) (M := M) g 1
          (deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g gT -
            deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g gU) ≤
        Q1 * Y ^ 2 := by
      calc
        (6 * K * JC) * covariantJetNormSq (I := I) (M := M) g 1
            (deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g gT -
              deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g gU) ≤
          (6 * K * JC) * (fr ^ 2 * Y ^ 2) :=
            mul_le_mul_of_nonneg_left harm hbase1
        _ = Q1 * Y ^ 2 := by
          simp only [Q1, mul_assoc]
    have hquad : covariantJetNormSq (I := I) (M := M) g 1
        (deTurckLieBackgroundDifferenceLoweredCoefficient (I := I) (M := M) g gT g_bg -
          deTurckLieBackgroundDifferenceLoweredCoefficient (I := I) (M := M) g gU g_bg) ≤
        Q0 * X ^ 2 + Q1 * Y ^ 2 := by
      have hout' : covariantJetNormSq (I := I) (M := M) g 1
          (deTurckLieBackgroundDifferenceLoweredCoefficient (I := I) (M := M) g gT g_bg -
            deTurckLieBackgroundDifferenceLoweredCoefficient (I := I) (M := M) g gU g_bg) ≤
          Q0 * covariantJetNormSq (I := I) (M := M) g 1
              (metricLoweredConnectionDifferenceCoefficient (I := I) g gT -
                metricLoweredConnectionDifferenceCoefficient (I := I) g gU) +
            (6 * K * JC) * covariantJetNormSq (I := I) (M := M) g 1
              (deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g gT -
                deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g gU) := by
        simpa only [Q0, JA, JC] using hout
      exact hout'.trans (add_le_add hpart0 hpart1)
    calc
      covariantJetNormSq (I := I) (M := M) g 1
          (deTurckLieBackgroundDifferenceLoweredCoefficient (I := I) (M := M) g gT g_bg -
            deTurckLieBackgroundDifferenceLoweredCoefficient (I := I) (M := M) g gU g_bg) ≤
        Q0 * X ^ 2 + Q1 * Y ^ 2 := hquad
      _ = (K0 * X) ^ 2 + (K1 * Y) ^ 2 := by
        rw [mul_pow, mul_pow, hK0sq, hK1sq]
      _ ≤ (K0 * X + K1 * Y) ^ 2 := by
        exact sq_add_sq_le_sum_sq (K0 * X) (K1 * Y)
          (mul_nonneg hK0 hX) (mul_nonneg hK1 hY)
      _ = (B0 R * D2 + B1 R * A * D2) ^ 2 := by
        rw [low_order_pairing_envelope_eq]

private theorem exists_deTurckLieBackgroundDifferenceLoweredCoefficient_first_order_bound
    (hDim : Module.finrank ℝ E = 3)
    (g g_bg : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀0 : 0 ≤ δ₀) (hδ₀ : δ₀ < 1) :
    ∃ B0 B1 : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B0 R) ∧
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B1 R) ∧
      ∀ (gT : SmoothRiemannianMetric I M)
        (T : SmoothCcTensor g 0 2)
        (_hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        (_hTtie : ∀ (x : M) (u v : TangentSpace I x),
          gT.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g T x u v)
        {δT : ℝ}
        (_hδT_le : δT ≤ δ₀) (_hδT0 : 0 ≤ δT)
        (_hδT : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δT)
        (A : ℝ), 0 ≤ A →
        covariantJetNormSq (I := I) (M := M) g 3 T ≤ A ^ 2 →
      covariantJetNormSq (I := I) (M := M) g 1
          (deTurckLieBackgroundDifferenceLoweredCoefficient (I := I) (M := M) g gT g_bg) ≤
        2 * ((B0 0 * A + B1 0 * A * A) ^ 2 +
          covariantJetNormSq (I := I) (M := M) g 1
            (deTurckLieBackgroundDifferenceLoweredCoefficient (I := I) (M := M) g g g_bg)) := by
  obtain ⟨B0, B1, hB0, hB1, hpair⟩ :=
    exists_deTurckLieBackgroundDifferenceLoweredCoefficient_difference_first_order_bound (I := I) (M := M) hDim g g_bg hδ₀0 hδ₀
  refine ⟨B0, B1, hB0, hB1, ?_⟩
  intro gT T hT hTtie δT hδT_le hδT0 hδT A hA hT3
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
  have hT2 : covariantJetNormSq (I := I) (M := M) g 2 T ≤ A ^ 2 :=
    (covariantJetNormSq_mono (I := I) (M := M) g (by omega) T).trans hT3
  have hzeroOp : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g (0 : SmoothCcTensor g 0 2)) 0 := by
    intro x v w
    rw [ccTensorBilinSymm_apply, ccTensorBilin_zero,
      ccTensorBilin_zero]
    norm_num
  have hpair0 : covariantJetNormSq (I := I) (M := M) g 1
      (deTurckLieBackgroundDifferenceLoweredCoefficient (I := I) (M := M) g gT g_bg -
        deTurckLieBackgroundDifferenceLoweredCoefficient (I := I) (M := M) g g g_bg) ≤
      (B0 0 * A + B1 0 * A * A) ^ 2 := by
    have hz2 : covariantJetNormSq (I := I) (M := M) g 2
        (0 : SmoothCcTensor g 0 2) ≤ (0 : ℝ) ^ 2 := by
      rw [covariantJetNormSq_zero]
      norm_num
    have hTU2 : covariantJetNormSq (I := I) (M := M) g 2
        (T - (0 : SmoothCcTensor g 0 2)) ≤ A ^ 2 := by
      simpa only [sub_zero] using hT2
    exact hpair gT g T (0 : SmoothCcTensor g 0 2)
        hT hzero hTtie hzeroTie
        hδT_le hδT0 hδT hδ₀0 (by norm_num)
        hzeroOp
        0 A A (by norm_num) hA hA hz2 hT3 hTU2
  have hdecomp : deTurckLieBackgroundDifferenceLoweredCoefficient (I := I) (M := M) g gT g_bg =
      (deTurckLieBackgroundDifferenceLoweredCoefficient (I := I) (M := M) g gT g_bg -
        deTurckLieBackgroundDifferenceLoweredCoefficient (I := I) (M := M) g g g_bg) +
      deTurckLieBackgroundDifferenceLoweredCoefficient (I := I) (M := M) g g g_bg := by
    module
  rw [hdecomp]
  exact (covariantJetNormSq_add_le (I := I) (M := M) g 1 _ _).trans
    (mul_le_mul_of_nonneg_left (add_le_add hpair0 le_rfl) (by norm_num))

omit [NeZero (Module.finrank ℝ E)] in
private theorem exists_deTurckLieBackgroundDifferenceCoefficient_difference_raw_bound
    (hDim : Module.finrank ℝ E = 3)
    (g g_bg : SmoothRiemannianMetric I M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ gT gU : SmoothRiemannianMetric I M,
      covariantJetNormSq (I := I) (M := M) g 1
          (deTurckLieBackgroundDifferenceCoefficient (I := I) (M := M) g gT g_bg -
            deTurckLieBackgroundDifferenceCoefficient (I := I) (M := M) g gU g_bg) ≤
        8 * C *
          (covariantJetNormSq (I := I) (M := M) g 2
              (slotInsertEndoCc (I := I) (M := M) g 3
                (metricComparisonEndomorphismField (I := I) (M := M) gU g)) *
            covariantJetNormSq (I := I) (M := M) g 1
              (deTurckLieBackgroundDifferenceLoweredCoefficient (I := I) (M := M) g gT g_bg -
                deTurckLieBackgroundDifferenceLoweredCoefficient (I := I) (M := M) g gU g_bg) +
           covariantJetNormSq (I := I) (M := M) g 2
              (slotInsertEndoCc (I := I) (M := M) g 3
                  (metricComparisonEndomorphismField (I := I) (M := M) gT g) -
                slotInsertEndoCc (I := I) (M := M) g 3
                  (metricComparisonEndomorphismField (I := I) (M := M) gU g)) *
            covariantJetNormSq (I := I) (M := M) g 1
              (deTurckLieBackgroundDifferenceLoweredCoefficient (I := I) (M := M) g gT g_bg)) := by
  obtain ⟨C, hC, happ, _⟩ :=
    exists_mixed_operatorFieldComposition_jet_bound hDim g 0 4 4 (Or.inl rfl)
  refine ⟨C, hC, ?_⟩
  intro gT gU
  let ST : SmoothCcTensor g 4 4 :=
    slotInsertEndoCc (I := I) (M := M) g 3
      (metricComparisonEndomorphismField (I := I) (M := M) gT g)
  let SU : SmoothCcTensor g 4 4 :=
    slotInsertEndoCc (I := I) (M := M) g 3
      (metricComparisonEndomorphismField (I := I) (M := M) gU g)
  let LT : SmoothCcTensor g 0 4 :=
    deTurckLieBackgroundDifferenceLoweredCoefficient (I := I) (M := M) g gT g_bg
  let LU : SmoothCcTensor g 0 4 :=
    deTurckLieBackgroundDifferenceLoweredCoefficient (I := I) (M := M) g gU g_bg
  let HT : SmoothCcTensor g 0 4 :=
    ccOperatorFieldComp (I := I) (M := M) g 0 4 4 ST LT
  let HU : SmoothCcTensor g 0 4 :=
    ccOperatorFieldComp (I := I) (M := M) g 0 4 4 SU LU
  have hhalf : HT - HU =
      ccOperatorFieldComp (I := I) (M := M) g 0 4 4 SU (LT - LU) +
        ccOperatorFieldComp (I := I) (M := M) g 0 4 4 (ST - SU) LT := by
    dsimp only [HT, HU]
    rw [operatorFieldComposition_sub_right, operatorFieldComposition_sub_left]
    module
  have hterm0 : covariantJetNormSq (I := I) (M := M) g 1
      (ccOperatorFieldComp (I := I) (M := M) g 0 4 4 SU (LT - LU)) ≤
      C * covariantJetNormSq (I := I) (M := M) g 2 SU *
        covariantJetNormSq (I := I) (M := M) g 1 (LT - LU) :=
    happ SU (LT - LU)
  have hterm1 : covariantJetNormSq (I := I) (M := M) g 1
      (ccOperatorFieldComp (I := I) (M := M) g 0 4 4 (ST - SU) LT) ≤
      C * covariantJetNormSq (I := I) (M := M) g 2 (ST - SU) *
        covariantJetNormSq (I := I) (M := M) g 1 LT :=
    happ (ST - SU) LT
  have hhalfJ : covariantJetNormSq (I := I) (M := M) g 1 (HT - HU) ≤
      2 * (C * covariantJetNormSq (I := I) (M := M) g 2 SU *
          covariantJetNormSq (I := I) (M := M) g 1 (LT - LU) +
        C * covariantJetNormSq (I := I) (M := M) g 2 (ST - SU) *
          covariantJetNormSq (I := I) (M := M) g 1 LT) := by
    rw [hhalf]
    exact (covariantJetNormSq_add_le (I := I) (M := M) g 1 _ _).trans
      (mul_le_mul_of_nonneg_left (add_le_add hterm0 hterm1) (by norm_num))
  have hcore : deTurckLieBackgroundDifferenceCoefficient (I := I) (M := M) g gT g_bg -
      deTurckLieBackgroundDifferenceCoefficient (I := I) (M := M) g gU g_bg =
      domDomCongrSection (I := I) g (Equiv.swap (0 : Fin 4) 1) (HT - HU) +
        (HT - HU) := by
    rw [deTurckLieBackgroundDifferenceCoefficient, deTurckLieBackgroundDifferenceCoefficient]
    change (domDomCongrSection (I := I) g (Equiv.swap (0 : Fin 4) 1) HT + HT) -
      (domDomCongrSection (I := I) g (Equiv.swap (0 : Fin 4) 1) HU + HU) = _
    rw [domDomCongrSection_sub]
    module
  calc
    covariantJetNormSq (I := I) (M := M) g 1
        (deTurckLieBackgroundDifferenceCoefficient (I := I) (M := M) g gT g_bg -
          deTurckLieBackgroundDifferenceCoefficient (I := I) (M := M) g gU g_bg) =
      covariantJetNormSq (I := I) (M := M) g 1
        (domDomCongrSection (I := I) g (Equiv.swap (0 : Fin 4) 1) (HT - HU) +
          (HT - HU)) := by rw [hcore]
    _ ≤ 2 * (covariantJetNormSq (I := I) (M := M) g 1
          (domDomCongrSection (I := I) g (Equiv.swap (0 : Fin 4) 1) (HT - HU)) +
        covariantJetNormSq (I := I) (M := M) g 1 (HT - HU)) :=
      covariantJetNormSq_add_le (I := I) (M := M) g 1 _ _
    _ = 4 * covariantJetNormSq (I := I) (M := M) g 1 (HT - HU) := by
      rw [covariantJetNormSq_domDomCongrSection]
      ring
    _ ≤ 4 * (2 * (C * covariantJetNormSq (I := I) (M := M) g 2 SU *
          covariantJetNormSq (I := I) (M := M) g 1 (LT - LU) +
        C * covariantJetNormSq (I := I) (M := M) g 2 (ST - SU) *
          covariantJetNormSq (I := I) (M := M) g 1 LT)) :=
      mul_le_mul_of_nonneg_left hhalfJ (by norm_num)
    _ = 8 * C *
        (covariantJetNormSq (I := I) (M := M) g 2 SU *
            covariantJetNormSq (I := I) (M := M) g 1 (LT - LU) +
          covariantJetNormSq (I := I) (M := M) g 2 (ST - SU) *
            covariantJetNormSq (I := I) (M := M) g 1 LT) := by ring

private theorem exists_deTurckLieBackgroundDifferenceCoefficient_difference_first_order_bound
    (hDim : Module.finrank ℝ E = 3)
    (g g_bg : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀0 : 0 ≤ δ₀) (hδ₀ : δ₀ < 1) :
    ∃ B : ℝ → ℝ → ℝ,
      (∀ R A : ℝ, 0 ≤ B R A) ∧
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
        (R A D2 : ℝ),
        0 ≤ R → 0 ≤ A → 0 ≤ D2 →
        covariantJetNormSq (I := I) (M := M) g 2 U ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 T ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 (T - U) ≤ D2 ^ 2 →
      covariantJetNormSq (I := I) (M := M) g 1
          (deTurckLieBackgroundDifferenceCoefficient (I := I) (M := M) g gT g_bg -
            deTurckLieBackgroundDifferenceCoefficient (I := I) (M := M) g gU g_bg) ≤
        (B R A * D2) ^ 2 := by
  obtain ⟨C, hC, hraw⟩ :=
    exists_deTurckLieBackgroundDifferenceCoefficient_difference_raw_bound (I := I) (M := M) hDim g g_bg
  obtain ⟨Cr, hCr, hrev⟩ := exists_metricComparisonEndomorphism_third_slot_covariantJetNormSq_two_bound (I := I) (M := M) g
  obtain ⟨P0, P1, hP0, hP1, hpair⟩ :=
    exists_deTurckLieBackgroundDifferenceLoweredCoefficient_difference_first_order_bound (I := I) (M := M) hDim g g_bg hδ₀0 hδ₀
  obtain ⟨D0, D1, hD0, hD1, hbdd⟩ :=
    exists_deTurckLieBackgroundDifferenceLoweredCoefficient_first_order_bound (I := I) (M := M) hDim g g_bg hδ₀0 hδ₀
  let fr : ℝ := Module.finrank ℝ E
  let J0 : ℝ := covariantJetNormSq (I := I) (M := M) g 1
    (deTurckLieBackgroundDifferenceLoweredCoefficient (I := I) (M := M) g g g_bg)
  let Q : ℝ → ℝ → ℝ → ℝ := fun R A D2 =>
    8 * C *
      ((Cr * (1 + R)) ^ 2 *
          (P0 R * D2 + P1 R * A * D2) ^ 2 +
        fr ^ 3 * D2 ^ 2 *
          (2 * ((D0 0 * A + D1 0 * A * A) ^ 2 + J0)))
  let K : ℝ → ℝ → ℝ := fun R A =>
    8 * C *
      ((Cr * (1 + R)) ^ 2 * (P0 R + P1 R * A) ^ 2 +
        fr ^ 3 *
          (2 * ((D0 0 * A + D1 0 * A * A) ^ 2 + J0)))
  let B : ℝ → ℝ → ℝ := fun R A => Real.sqrt (K R A)
  refine ⟨B, fun R A => Real.sqrt_nonneg _, ?_⟩
  intro gT gU T U hT hU hTtie hUtie
    δT δU hδT_le hδT0 hδT hδU_le hδU0 hδU
    R A D2 hR hA hD2 hU2 hT3 hTU2
  have hSU : covariantJetNormSq (I := I) (M := M) g 2
      (slotInsertEndoCc (I := I) (M := M) g 3
        (metricComparisonEndomorphismField (I := I) (M := M) gU g)) ≤
      (Cr * (1 + R)) ^ 2 :=
    hrev gU U hU hUtie R hR hU2
  have hSD : covariantJetNormSq (I := I) (M := M) g 2
      (slotInsertEndoCc (I := I) (M := M) g 3
          (metricComparisonEndomorphismField (I := I) (M := M) gT g) -
        slotInsertEndoCc (I := I) (M := M) g 3
          (metricComparisonEndomorphismField (I := I) (M := M) gU g)) ≤
      fr ^ 3 * D2 ^ 2 :=
    (metricComparisonEndomorphism_third_slot_difference_covariantJetNormSq_two_le (I := I) (M := M) g gT gU T U
      hT hU hTtie hUtie).trans
      (mul_le_mul_of_nonneg_left hTU2 (by positivity))
  have hLP : covariantJetNormSq (I := I) (M := M) g 1
      (deTurckLieBackgroundDifferenceLoweredCoefficient (I := I) (M := M) g gT g_bg -
        deTurckLieBackgroundDifferenceLoweredCoefficient (I := I) (M := M) g gU g_bg) ≤
      (P0 R * D2 + P1 R * A * D2) ^ 2 :=
    hpair gT gU T U hT hU hTtie hUtie
      hδT_le hδT0 hδT hδU_le hδU0 hδU
      R A D2 hR hA hD2 hU2 hT3 hTU2
  have hLT : covariantJetNormSq (I := I) (M := M) g 1
      (deTurckLieBackgroundDifferenceLoweredCoefficient (I := I) (M := M) g gT g_bg) ≤
      2 * ((D0 0 * A + D1 0 * A * A) ^ 2 + J0) := by
    simpa only [J0] using
      hbdd gT T hT hTtie hδT_le hδT0 hδT A hA hT3
  have hSU0 : 0 ≤ covariantJetNormSq (I := I) (M := M) g 2
      (slotInsertEndoCc (I := I) (M := M) g 3
        (metricComparisonEndomorphismField (I := I) (M := M) gU g)) :=
    covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g _
  have hLP0 : 0 ≤ covariantJetNormSq (I := I) (M := M) g 1
      (deTurckLieBackgroundDifferenceLoweredCoefficient (I := I) (M := M) g gT g_bg -
        deTurckLieBackgroundDifferenceLoweredCoefficient (I := I) (M := M) g gU g_bg) :=
    covariantJetNormSq_nonneg (I := I) (M := M) (m := 1) g _
  have hSD0 : 0 ≤ covariantJetNormSq (I := I) (M := M) g 2
      (slotInsertEndoCc (I := I) (M := M) g 3
          (metricComparisonEndomorphismField (I := I) (M := M) gT g) -
        slotInsertEndoCc (I := I) (M := M) g 3
          (metricComparisonEndomorphismField (I := I) (M := M) gU g)) :=
    covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g _
  have hLT0 : 0 ≤ covariantJetNormSq (I := I) (M := M) g 1
      (deTurckLieBackgroundDifferenceLoweredCoefficient (I := I) (M := M) g gT g_bg) :=
    covariantJetNormSq_nonneg (I := I) (M := M) (m := 1) g _
  have hRU : 0 ≤ (Cr * (1 + R)) ^ 2 := sq_nonneg _
  have hRP : 0 ≤ (P0 R * D2 + P1 R * A * D2) ^ 2 := sq_nonneg _
  have hRD : 0 ≤ fr ^ 3 * D2 ^ 2 := by positivity
  have hRL : 0 ≤ 2 * ((D0 0 * A + D1 0 * A * A) ^ 2 + J0) := by
    have hJ0 : 0 ≤ J0 := covariantJetNormSq_nonneg (I := I) (M := M) (m := 1) g _
    exact mul_nonneg (by norm_num) (add_nonneg (sq_nonneg _) hJ0)
  have hprod0 :
      covariantJetNormSq (I := I) (M := M) g 2
          (slotInsertEndoCc (I := I) (M := M) g 3
            (metricComparisonEndomorphismField (I := I) (M := M) gU g)) *
        covariantJetNormSq (I := I) (M := M) g 1
          (deTurckLieBackgroundDifferenceLoweredCoefficient (I := I) (M := M) g gT g_bg -
            deTurckLieBackgroundDifferenceLoweredCoefficient (I := I) (M := M) g gU g_bg) ≤
      (Cr * (1 + R)) ^ 2 *
        (P0 R * D2 + P1 R * A * D2) ^ 2 :=
    (mul_le_mul_of_nonneg_right hSU hLP0).trans
      (mul_le_mul_of_nonneg_left hLP hRU)
  have hprod1 :
      covariantJetNormSq (I := I) (M := M) g 2
          (slotInsertEndoCc (I := I) (M := M) g 3
              (metricComparisonEndomorphismField (I := I) (M := M) gT g) -
            slotInsertEndoCc (I := I) (M := M) g 3
              (metricComparisonEndomorphismField (I := I) (M := M) gU g)) *
        covariantJetNormSq (I := I) (M := M) g 1
          (deTurckLieBackgroundDifferenceLoweredCoefficient (I := I) (M := M) g gT g_bg) ≤
      fr ^ 3 * D2 ^ 2 *
        (2 * ((D0 0 * A + D1 0 * A * A) ^ 2 + J0)) :=
    (mul_le_mul_of_nonneg_right hSD hLT0).trans
      (mul_le_mul_of_nonneg_left hLT hRD)
  have hout := hraw gT gU
  have hcoef : 0 ≤ 8 * C := mul_nonneg (by norm_num) hC
  have hmain : covariantJetNormSq (I := I) (M := M) g 1
      (deTurckLieBackgroundDifferenceCoefficient (I := I) (M := M) g gT g_bg -
        deTurckLieBackgroundDifferenceCoefficient (I := I) (M := M) g gU g_bg) ≤ Q R A D2 := by
    exact hout.trans
      (mul_le_mul_of_nonneg_left (add_le_add hprod0 hprod1) hcoef)
  have hK : 0 ≤ K R A := by
    dsimp only [K]
    exact mul_nonneg hcoef
      (add_nonneg (mul_nonneg hRU (sq_nonneg _))
        (mul_nonneg (by positivity) hRL))
  have hBsq : (B R A) ^ 2 = K R A := by
    simpa only [B] using Real.sq_sqrt hK
  have hQeq : Q R A D2 = K R A * D2 ^ 2 := by
    dsimp only [Q, K]
    ring
  calc
    covariantJetNormSq (I := I) (M := M) g 1
        (deTurckLieBackgroundDifferenceCoefficient (I := I) (M := M) g gT g_bg -
          deTurckLieBackgroundDifferenceCoefficient (I := I) (M := M) g gU g_bg) ≤ Q R A D2 := hmain
    _ = K R A * D2 ^ 2 := hQeq
    _ = (B R A * D2) ^ 2 := by rw [mul_pow, hBsq]

private noncomputable def deTurckLieBackgroundDifferencePairTrace
    (g : SmoothRiemannianMetric I M) (S : SmoothCcTensor g 0 4) :
    SmoothCcTensor g 2 6 :=
  rsDomDomCongrSection (I := I) (M := M) g 2 6 pairTracePermutation
    (slotExtendIter (I := I) (M := M) g 0 4 2 S)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
private theorem deTurckLieBackgroundDifferencePairTrace_sub
    (g : SmoothRiemannianMetric I M) (A B : SmoothCcTensor g 0 4) :
    deTurckLieBackgroundDifferencePairTrace (I := I) (M := M) g (A - B) =
      deTurckLieBackgroundDifferencePairTrace (I := I) (M := M) g A -
        deTurckLieBackgroundDifferencePairTrace (I := I) (M := M) g B := by
  unfold deTurckLieBackgroundDifferencePairTrace
  rw [DifferentialGeometry.Analysis.Spectral.slotExtendIter_sub, rsDomDomCongr_sub]

omit [NeZero (Module.finrank ℝ E)] in
private theorem covariantJetNormSq_one_deTurckLieBackgroundDifferencePairTrace_le
    (g : SmoothRiemannianMetric I M) (S : SmoothCcTensor g 0 4) :
    covariantJetNormSq (I := I) (M := M) g 1
        (deTurckLieBackgroundDifferencePairTrace (I := I) (M := M) g S) ≤
      (Module.finrank ℝ E : ℝ) ^ 2 *
        covariantJetNormSq (I := I) (M := M) g 1 S := by
  unfold deTurckLieBackgroundDifferencePairTrace
  rw [covariantJetNormSq_rsDomDomCongrSection]
  exact covariantJetNormSq_slotExtendIter_le g 0 4 2 S

private theorem exists_deTurckLieBackgroundDifferenceCoefficient_first_order_bound
    (hDim : Module.finrank ℝ E = 3)
    (g g_bg : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀0 : 0 ≤ δ₀) (hδ₀ : δ₀ < 1) :
    ∃ B : ℝ → ℝ,
      (∀ A : ℝ, 0 ≤ A → 0 ≤ B A) ∧
      ∀ (gT : SmoothRiemannianMetric I M)
        (T : SmoothCcTensor g 0 2)
        (_hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        (_hTtie : ∀ (x : M) (u v : TangentSpace I x),
          gT.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g T x u v)
        {δT : ℝ}
        (_hδT_le : δT ≤ δ₀) (_hδT0 : 0 ≤ δT)
        (_hδT : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δT)
        (A : ℝ), 0 ≤ A →
        covariantJetNormSq (I := I) (M := M) g 3 T ≤ A ^ 2 →
      covariantJetNormSq (I := I) (M := M) g 1
          (deTurckLieBackgroundDifferenceCoefficient (I := I) (M := M) g gT g_bg) ≤
        (B A) ^ 2 := by
  obtain ⟨P, hP, hpair⟩ :=
    exists_deTurckLieBackgroundDifferenceCoefficient_difference_first_order_bound (I := I) (M := M) hDim g g_bg hδ₀0 hδ₀
  let J0 : ℝ := covariantJetNormSq (I := I) (M := M) g 1
    (deTurckLieBackgroundDifferenceCoefficient (I := I) (M := M) g g g_bg)
  let Q : ℝ → ℝ := fun A => 2 * ((P 0 A * A) ^ 2 + J0)
  let B : ℝ → ℝ := fun A => Real.sqrt (Q A)
  have hJ0 : 0 ≤ J0 := covariantJetNormSq_nonneg (I := I) (M := M) (m := 1) g _
  have hQ : ∀ A : ℝ, 0 ≤ Q A := by
    intro A
    exact mul_nonneg (by norm_num) (add_nonneg (sq_nonneg _) hJ0)
  refine ⟨B, fun A _ => Real.sqrt_nonneg _, ?_⟩
  intro gT T hT hTtie δT hδT_le hδT0 hδT A hA hT3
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
        (0 : SmoothCcTensor g 0 2)) 0 := by
    intro x v w
    rw [ccTensorBilinSymm_apply, ccTensorBilin_zero,
      ccTensorBilin_zero]
    norm_num
  have hT2 : covariantJetNormSq (I := I) (M := M) g 2 T ≤ A ^ 2 :=
    (covariantJetNormSq_mono (I := I) (M := M) g (by omega) T).trans hT3
  have hz2 : covariantJetNormSq (I := I) (M := M) g 2
      (0 : SmoothCcTensor g 0 2) ≤ (0 : ℝ) ^ 2 := by
    rw [covariantJetNormSq_zero]
    norm_num
  have hTU2 : covariantJetNormSq (I := I) (M := M) g 2
      (T - (0 : SmoothCcTensor g 0 2)) ≤ A ^ 2 := by
    simpa only [sub_zero] using hT2
  have hpair0 : covariantJetNormSq (I := I) (M := M) g 1
      (deTurckLieBackgroundDifferenceCoefficient (I := I) (M := M) g gT g_bg -
        deTurckLieBackgroundDifferenceCoefficient (I := I) (M := M) g g g_bg) ≤
      (P 0 A * A) ^ 2 :=
    hpair gT g T (0 : SmoothCcTensor g 0 2)
      hT hzero hTtie hzeroTie
      hδT_le hδT0 hδT hδ₀0 (by norm_num) hzeroOp
      0 A A (by norm_num) hA hA hz2 hT3 hTU2
  have hdecomp : deTurckLieBackgroundDifferenceCoefficient (I := I) (M := M) g gT g_bg =
      (deTurckLieBackgroundDifferenceCoefficient (I := I) (M := M) g gT g_bg -
        deTurckLieBackgroundDifferenceCoefficient (I := I) (M := M) g g g_bg) +
      deTurckLieBackgroundDifferenceCoefficient (I := I) (M := M) g g g_bg := by
    module
  have hmain : covariantJetNormSq (I := I) (M := M) g 1
      (deTurckLieBackgroundDifferenceCoefficient (I := I) (M := M) g gT g_bg) ≤ Q A := by
    rw [hdecomp]
    exact (covariantJetNormSq_add_le (I := I) (M := M) g 1 _ _).trans
      (mul_le_mul_of_nonneg_left (add_le_add hpair0 le_rfl) (by norm_num))
  have hBsq : (B A) ^ 2 = Q A := by
    simpa only [B] using Real.sq_sqrt (hQ A)
  rw [hBsq]
  exact hmain

theorem exists_deTurckLieConnectionDifferenceDerivCoeffField_background_difference_jet_one_difference_bound
    (hDim : Module.finrank ℝ E = 3)
    (g g_bg : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀0 : 0 ≤ δ₀) (hδ₀ : δ₀ < 1) :
    ∃ ρ : ℝ, ∃ B0 : ℝ → ℝ → ℝ, ∃ B1 : ℝ → ℝ,
      0 < ρ ∧
      (∀ R A : ℝ, 0 ≤ B0 R A) ∧
      (∀ A : ℝ, 0 ≤ B1 A) ∧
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
          (ccTensorBilinSymm (I := I) g U) δU),
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ ρ →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ ≤ ρ →
        ∀ (R A D2 : ℝ), 0 ≤ R → 0 ≤ A → 0 ≤ D2 →
        covariantJetNormSq (I := I) (M := M) g 2 U ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 T ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 (T - U) ≤ D2 ^ 2 →
      let N := ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (T - U)‖
      covariantJetNormSq (I := I) (M := M) g 1
          ((deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g gT g_bg -
              deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g gT g) -
            (deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g gU g_bg -
              deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g gU g)) ≤
        (B0 R A * D2 + B1 A * N) ^ 2 := by
  obtain ⟨C, hC, happ, _⟩ :=
    exists_mixed_operatorFieldComposition_jet_bound hDim g 2 6 2 (Or.inl rfl)
  obtain ⟨Bc, hBc, hcore⟩ :=
    exists_deTurckLieBackgroundDifferenceCoefficient_difference_first_order_bound (I := I) (M := M) hDim g g_bg hδ₀0 hδ₀
  obtain ⟨Bt, hBt, hcoreBdd⟩ :=
    exists_deTurckLieBackgroundDifferenceCoefficient_first_order_bound (I := I) (M := M) hDim g g_bg hδ₀0 hδ₀
  obtain ⟨ρ, Cp, Pb, hρ, hCp, hPb, htracePair, htraceBdd⟩ :=
    pairTrace_h2_bounds hDim g
  let fr : ℝ := Module.finrank ℝ E
  let K0 : ℝ → ℝ → ℝ := fun R A =>
    2 * C * Pb ^ 2 * (fr * Bc R A) ^ 2
  let K1 : ℝ → ℝ := fun A =>
    2 * C * Cp ^ 2 * (fr * Bt A) ^ 2
  let B0 : ℝ → ℝ → ℝ := fun R A => Real.sqrt (K0 R A)
  let B1 : ℝ → ℝ := fun A => Real.sqrt (K1 A)
  refine ⟨ρ, B0, B1, hρ, fun R A => Real.sqrt_nonneg _,
    fun A => Real.sqrt_nonneg _, ?_⟩
  intro gT gU T U hT hU hTtie hUtie
    δT δU hδT_le hδT0 hδT hδU_le hδU0 hδU
    hTHs hUHs R A D2 hR hA hD2 hU2 hT3 hTU2
  dsimp only
  let N : ℝ :=
    ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (T - U)‖
  let PT : SmoothCcTensor g 6 2 :=
    cometricDoublePairTraceCoefficient g gT
  let PU : SmoothCcTensor g 6 2 :=
    cometricDoublePairTraceCoefficient g gU
  let XT : SmoothCcTensor g 2 6 :=
    deTurckLieBackgroundDifferencePairTrace (I := I) (M := M) g
      (deTurckLieBackgroundDifferenceCoefficient (I := I) (M := M) g gT g_bg)
  let XU : SmoothCcTensor g 2 6 :=
    deTurckLieBackgroundDifferencePairTrace (I := I) (M := M) g
      (deTurckLieBackgroundDifferenceCoefficient (I := I) (M := M) g gU g_bg)
  let YT : SmoothCcTensor g 2 2 :=
    ccOperatorFieldComp (I := I) (M := M) g 2 6 2 PT XT
  let YU : SmoothCcTensor g 2 2 :=
    ccOperatorFieldComp (I := I) (M := M) g 2 6 2 PU XU
  let FT : SmoothCcTensor g 2 2 :=
    deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g gT g_bg -
      deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g gT g
  let FU : SmoothCcTensor g 2 2 :=
    deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g gU g_bg -
      deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g gU g
  have hFT : FT = (-1 : ℝ) • YT := by
    dsimp only [FT, YT, PT, XT]
    simpa only [deTurckLieBackgroundDifferencePairTrace] using
      (deTurckLieConnectionDifferenceDerivative_backgroundDifference_eq (I := I) (M := M) g g_bg gT)
  have hFU : FU = (-1 : ℝ) • YU := by
    dsimp only [FU, YU, PU, XU]
    simpa only [deTurckLieBackgroundDifferencePairTrace] using
      (deTurckLieConnectionDifferenceDerivative_backgroundDifference_eq (I := I) (M := M) g g_bg gU)
  have hFsub : FT - FU = (-1 : ℝ) • (YT - YU) := by
    rw [hFT, hFU]
    exact neg_smul_sub YT YU
  have hYsub : YT - YU =
      ccOperatorFieldComp (I := I) (M := M) g 2 6 2 PU (XT - XU) +
        ccOperatorFieldComp (I := I) (M := M) g 2 6 2 (PT - PU) XT := by
    dsimp only [YT, YU]
    exact operatorFieldComposition_sub_apply_bilinear (I := I) (M := M) g PT PU XT XU
  have hXsub : XT - XU =
      deTurckLieBackgroundDifferencePairTrace (I := I) (M := M) g
        (deTurckLieBackgroundDifferenceCoefficient (I := I) (M := M) g gT g_bg -
          deTurckLieBackgroundDifferenceCoefficient (I := I) (M := M) g gU g_bg) := by
    simpa only [XT, XU] using
      (deTurckLieBackgroundDifferencePairTrace_sub (I := I) (M := M) g
        (deTurckLieBackgroundDifferenceCoefficient (I := I) (M := M) g gT g_bg)
        (deTurckLieBackgroundDifferenceCoefficient (I := I) (M := M) g gU g_bg)).symm
  have hTHsp : ‖ccTensorToHs (I := I) (M := M) g 2
      (2 : ℝ) T‖ ≤ ρ := hTHs
  have hUHsp : ‖ccTensorToHs (I := I) (M := M) g 2
      (2 : ℝ) U‖ ≤ ρ := hUHs
  have hTHsb : ‖ccTensorToHs (I := I) (M := M) g 2
      (2 : ℝ) T‖ ≤ ρ := hTHs
  have hUHsb : ‖ccTensorToHs (I := I) (M := M) g 2
      (2 : ℝ) U‖ ≤ ρ := hUHs
  have hPU : covariantJetNormSq (I := I) (M := M) g 2 PU ≤ Pb ^ 2 := by
    simpa only [PU] using htraceBdd U gU hUtie hUHsb
  have hPD : covariantJetNormSq (I := I) (M := M) g 2 (PT - PU) ≤
      (Cp * N) ^ 2 := by
    simpa only [PT, PU, N] using
      htracePair T U gT gU hTtie hUtie hTHsp hUHsp
  have hcoreD : covariantJetNormSq (I := I) (M := M) g 1
      (deTurckLieBackgroundDifferenceCoefficient (I := I) (M := M) g gT g_bg -
        deTurckLieBackgroundDifferenceCoefficient (I := I) (M := M) g gU g_bg) ≤
      (Bc R A * D2) ^ 2 :=
    hcore gT gU T U hT hU hTtie hUtie
      hδT_le hδT0 hδT hδU_le hδU0 hδU
      R A D2 hR hA hD2 hU2 hT3 hTU2
  have hcoreT : covariantJetNormSq (I := I) (M := M) g 1
      (deTurckLieBackgroundDifferenceCoefficient (I := I) (M := M) g gT g_bg) ≤ (Bt A) ^ 2 :=
    hcoreBdd gT T hT hTtie hδT_le hδT0 hδT A hA hT3
  have hXD : covariantJetNormSq (I := I) (M := M) g 1 (XT - XU) ≤
      (fr * Bc R A * D2) ^ 2 := by
    rw [hXsub]
    calc
      covariantJetNormSq (I := I) (M := M) g 1
          (deTurckLieBackgroundDifferencePairTrace (I := I) (M := M) g
            (deTurckLieBackgroundDifferenceCoefficient (I := I) (M := M) g gT g_bg -
              deTurckLieBackgroundDifferenceCoefficient (I := I) (M := M) g gU g_bg)) ≤
        fr ^ 2 * covariantJetNormSq (I := I) (M := M) g 1
          (deTurckLieBackgroundDifferenceCoefficient (I := I) (M := M) g gT g_bg -
            deTurckLieBackgroundDifferenceCoefficient (I := I) (M := M) g gU g_bg) :=
        covariantJetNormSq_one_deTurckLieBackgroundDifferencePairTrace_le (I := I) (M := M) g _
      _ ≤ fr ^ 2 * (Bc R A * D2) ^ 2 :=
        mul_le_mul_of_nonneg_left hcoreD (sq_nonneg _)
      _ = (fr * Bc R A * D2) ^ 2 := by
        simp only [mul_pow, mul_assoc]
  have hXT : covariantJetNormSq (I := I) (M := M) g 1 XT ≤
      (fr * Bt A) ^ 2 := by
    dsimp only [XT]
    calc
      covariantJetNormSq (I := I) (M := M) g 1
          (deTurckLieBackgroundDifferencePairTrace (I := I) (M := M) g
            (deTurckLieBackgroundDifferenceCoefficient (I := I) (M := M) g gT g_bg)) ≤
        fr ^ 2 * covariantJetNormSq (I := I) (M := M) g 1
          (deTurckLieBackgroundDifferenceCoefficient (I := I) (M := M) g gT g_bg) :=
        covariantJetNormSq_one_deTurckLieBackgroundDifferencePairTrace_le (I := I) (M := M) g _
      _ ≤ fr ^ 2 * (Bt A) ^ 2 :=
        mul_le_mul_of_nonneg_left hcoreT (sq_nonneg _)
      _ = (fr * Bt A) ^ 2 := by rw [mul_pow]
  have hPU0 : 0 ≤ covariantJetNormSq (I := I) (M := M) g 2 PU :=
    covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g _
  have hPD0 : 0 ≤ covariantJetNormSq (I := I) (M := M) g 2 (PT - PU) :=
    covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g _
  have hXD0 : 0 ≤ covariantJetNormSq (I := I) (M := M) g 1 (XT - XU) :=
    covariantJetNormSq_nonneg (I := I) (M := M) (m := 1) g _
  have hXT0 : 0 ≤ covariantJetNormSq (I := I) (M := M) g 1 XT :=
    covariantJetNormSq_nonneg (I := I) (M := M) (m := 1) g _
  have hprod0 : C * covariantJetNormSq (I := I) (M := M) g 2 PU *
        covariantJetNormSq (I := I) (M := M) g 1 (XT - XU) ≤
      C * Pb ^ 2 * (fr * Bc R A * D2) ^ 2 :=
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hPU hC) hXD0).trans
      (mul_le_mul_of_nonneg_left hXD
        (mul_nonneg hC (sq_nonneg _)))
  have hprod1 : C * covariantJetNormSq (I := I) (M := M) g 2 (PT - PU) *
        covariantJetNormSq (I := I) (M := M) g 1 XT ≤
      C * (Cp * N) ^ 2 * (fr * Bt A) ^ 2 :=
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hPD hC) hXT0).trans
      (mul_le_mul_of_nonneg_left hXT
        (mul_nonneg hC (sq_nonneg _)))
  have hYraw : covariantJetNormSq (I := I) (M := M) g 1 (YT - YU) ≤
      2 * (C * covariantJetNormSq (I := I) (M := M) g 2 PU *
            covariantJetNormSq (I := I) (M := M) g 1 (XT - XU) +
        C * covariantJetNormSq (I := I) (M := M) g 2 (PT - PU) *
            covariantJetNormSq (I := I) (M := M) g 1 XT) := by
    rw [hYsub]
    exact (covariantJetNormSq_add_le (I := I) (M := M) g 1 _ _).trans
      (mul_le_mul_of_nonneg_left
        (add_le_add (happ PU (XT - XU)) (happ (PT - PU) XT))
        (by norm_num))
  have hY : covariantJetNormSq (I := I) (M := M) g 1 (YT - YU) ≤
      2 * (C * Pb ^ 2 * (fr * Bc R A * D2) ^ 2 +
        C * (Cp * N) ^ 2 * (fr * Bt A) ^ 2) :=
    hYraw.trans
      (mul_le_mul_of_nonneg_left (add_le_add hprod0 hprod1) (by norm_num))
  have hK0 : 0 ≤ K0 R A := by
    dsimp only [K0]
    exact mul_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) hC) (sq_nonneg _))
      (sq_nonneg _)
  have hK1 : 0 ≤ K1 A := by
    dsimp only [K1]
    exact mul_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) hC) (sq_nonneg _))
      (sq_nonneg _)
  have hB0sq : (B0 R A) ^ 2 = K0 R A := by
    simpa only [B0] using Real.sq_sqrt hK0
  have hB1sq : (B1 A) ^ 2 = K1 A := by
    simpa only [B1] using Real.sq_sqrt hK1
  have hsplitSq :
      2 * (C * Pb ^ 2 * (fr * Bc R A * D2) ^ 2 +
          C * (Cp * N) ^ 2 * (fr * Bt A) ^ 2) =
        (B0 R A * D2) ^ 2 + (B1 A * N) ^ 2 := by
    calc
      2 * (C * Pb ^ 2 * (fr * Bc R A * D2) ^ 2 +
          C * (Cp * N) ^ 2 * (fr * Bt A) ^ 2) =
        K0 R A * D2 ^ 2 + K1 A * N ^ 2 := by
          simpa only [K0, K1] using
            pairing_product_bound_split C Pb fr (Bc R A) Cp N (Bt A) D2
      _ = (B0 R A) ^ 2 * D2 ^ 2 + (B1 A) ^ 2 * N ^ 2 := by
        rw [hB0sq, hB1sq]
      _ = (B0 R A * D2) ^ 2 + (B1 A * N) ^ 2 := by
        rw [mul_pow, mul_pow]
  have hN : 0 ≤ N := norm_nonneg _
  have hZ0 : 0 ≤ B0 R A * D2 :=
    mul_nonneg (Real.sqrt_nonneg _) hD2
  have hZ1 : 0 ≤ B1 A * N :=
    mul_nonneg (Real.sqrt_nonneg _) hN
  have hFjet : covariantJetNormSq (I := I) (M := M) g 1 (FT - FU) =
      covariantJetNormSq (I := I) (M := M) g 1 (YT - YU) := by
    rw [hFsub]
    simpa only [neg_one_sq, one_mul] using
      (covariantJetNormSq_smul (I := I) (M := M) g 1 (-1 : ℝ) (YT - YU))
  change covariantJetNormSq (I := I) (M := M) g 1 (FT - FU) ≤
    (B0 R A * D2 + B1 A * N) ^ 2
  rw [hFjet]
  calc
    covariantJetNormSq (I := I) (M := M) g 1 (YT - YU) ≤
        2 * (C * Pb ^ 2 * (fr * Bc R A * D2) ^ 2 +
          C * (Cp * N) ^ 2 * (fr * Bt A) ^ 2) := hY
    _ = (B0 R A * D2) ^ 2 + (B1 A * N) ^ 2 := hsplitSq
    _ ≤ (B0 R A * D2 + B1 A * N) ^ 2 := by
      exact sq_add_sq_le_sum_sq _ _ hZ0 hZ1

private noncomputable def endomorphismInsertionPair
    (g : SmoothRiemannianMetric I M)
    (Λ : ContMDiffSection I (E →L[ℝ] E) ∞
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x)) :
    SmoothCcTensor g 2 2 :=
  let X := slotInsertEndoCc (I := I) (M := M) g 1 Λ
  X + reindexCoefficientInputSlots (I := I) (M := M) g 2 2
    (rsDomDomCongrSection (I := I) (M := M) g 2 2
      (Equiv.swap (0 : Fin 2) 1) X)
    (Equiv.swap (0 : Fin 2) 1)

omit [NeZero (Module.finrank ℝ E)] in
private theorem covariantJetNormSq_one_endomorphismInsertionPair_le
    (g : SmoothRiemannianMetric I M)
    (Λ : ContMDiffSection I (E →L[ℝ] E) ∞
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x)) :
    covariantJetNormSq (I := I) (M := M) g 1
        (endomorphismInsertionPair (I := I) (M := M) g Λ) ≤
      4 * (Module.finrank ℝ E : ℝ) *
        covariantJetNormSq (I := I) (M := M) g 1
          (slotInsertEndoCc (I := I) (M := M) g 0 Λ) := by
  let X : SmoothCcTensor g 2 2 :=
    slotInsertEndoCc (I := I) (M := M) g 1 Λ
  let Y : SmoothCcTensor g 2 2 :=
    reindexCoefficientInputSlots (I := I) (M := M) g 2 2
      (rsDomDomCongrSection (I := I) (M := M) g 2 2
        (Equiv.swap (0 : Fin 2) 1) X)
      (Equiv.swap (0 : Fin 2) 1)
  have hY : covariantJetNormSq (I := I) (M := M) g 1 Y =
      covariantJetNormSq (I := I) (M := M) g 1 X := by
    dsimp only [Y]
    rw [covariantJetNormSq_reindexCoefficientInputSlots, covariantJetNormSq_rsDomDomCongrSection]
  have hX : covariantJetNormSq (I := I) (M := M) g 1 X ≤
      (Module.finrank ℝ E : ℝ) *
        covariantJetNormSq (I := I) (M := M) g 1
          (slotInsertEndoCc (I := I) (M := M) g 0 Λ) := by
    simpa only [X, pow_one] using
      DifferentialGeometry.Analysis.Sobolev.covariantJetNormSq_slotInsertEndoCc_le g 1 1 Λ
  change covariantJetNormSq (I := I) (M := M) g 1 (X + Y) ≤ _
  calc
    covariantJetNormSq (I := I) (M := M) g 1 (X + Y) ≤
        2 * (covariantJetNormSq (I := I) (M := M) g 1 X +
          covariantJetNormSq (I := I) (M := M) g 1 Y) :=
      covariantJetNormSq_add_le (I := I) (M := M) g 1 X Y
    _ = 4 * covariantJetNormSq (I := I) (M := M) g 1 X := by
      rw [hY]
      ring
    _ ≤ 4 * ((Module.finrank ℝ E : ℝ) *
        covariantJetNormSq (I := I) (M := M) g 1
          (slotInsertEndoCc (I := I) (M := M) g 0 Λ)) :=
      mul_le_mul_of_nonneg_left hX (by norm_num)
    _ = 4 * (Module.finrank ℝ E : ℝ) *
        covariantJetNormSq (I := I) (M := M) g 1
          (slotInsertEndoCc (I := I) (M := M) g 0 Λ) := by ring

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
private theorem endomorphismInsertionPair_sub
    (g : SmoothRiemannianMetric I M)
    (Λ Γ : ContMDiffSection I (E →L[ℝ] E) ∞
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x)) :
    endomorphismInsertionPair (I := I) (M := M) g (Λ - Γ) =
      endomorphismInsertionPair (I := I) (M := M) g Λ -
        endomorphismInsertionPair (I := I) (M := M) g Γ := by
  unfold endomorphismInsertionPair
  dsimp only
  rw [slotInsertEndoCc_sub]
  rw [rsDomDomCongr_sub, reindexCoefficientInputSlots_sub]
  module

private noncomputable def deTurckInsertionCorrectionEndomorphism
    (g gm g_bg : SmoothRiemannianMetric I M) :
    ContMDiffSection I (E →L[ℝ] E) ∞
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x) :=
  (deTurckVectorFieldCovariantDerivativeEndomorphismSection (I := I) (M := M) gm g_bg -
      deTurckVectorFieldCovariantDerivativeEndomorphismSection (I := I) (M := M) gm g) +
    endoDiffSection (I := I) (M := M) g gm g_bg

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
omit [SigmaCompactSpace M] in
private lemma deTurckInsertionCorrectionEndomorphism_apply
    (g gm g_bg : SmoothRiemannianMetric I M) (x : M) :
    deTurckInsertionCorrectionEndomorphism (I := I) (M := M) g gm g_bg x =
      (deTurckVectorFieldCovariantDerivativeEndomorphism (I := I) gm g_bg x -
        deTurckVectorFieldCovariantDerivativeEndomorphism (I := I) gm g x) +
      (lieCorrectionZeroNEndo (I := I) g gm g_bg x -
        lieCorrectionZeroNEndo (I := I) g gm g x) := by
  rw [deTurckInsertionCorrectionEndomorphism]
  change (_ - _) + endoDiffSection (I := I) (M := M) g gm g_bg x = _
  have hdiff : endoDiffSection (I := I) (M := M) g gm g_bg x =
      lieCorrectionZeroNEndo (I := I) g gm g_bg x -
        lieCorrectionZeroNEndo (I := I) g gm g x := by
    change PDE.DeTurck.connectionDifference (I := I) gm g x
          ((PDE.DeTurck.deTurckVF (I := I) gm g : ∀ b : M, TangentSpace I b) x) -
        PDE.DeTurck.connectionDifference (I := I) gm g x
          ((PDE.DeTurck.deTurckVF (I := I) gm g_bg : ∀ b : M, TangentSpace I b) x) = _
    exact (nEndo_diff (I := I) (M := M) g gm g_bg x).symm
  rw [hdiff]
  simp only [deTurckVectorFieldCovariantDerivativeEndomorphismSection_apply]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
omit [SigmaCompactSpace M] in
private theorem deTurckLieInsertionCorrection_eq_endomorphismInsertionPair
    (g gm g_bg : SmoothRiemannianMetric I M) :
    (deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g gm g_bg -
        deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g gm g) +
      (lieCorrectionZeroInsertion (I := I) (M := M) g gm g_bg -
        lieCorrectionZeroInsertion (I := I) (M := M) g gm g) =
      endomorphismInsertionPair (I := I) (M := M) g
        (deTurckInsertionCorrectionEndomorphism (I := I) (M := M) g gm g_bg) := by
  classical
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  apply ContinuousLinearMap.ext
  intro D
  apply Tensor0SSpace.toModel_injective
  apply ContinuousMultilinearMap.ext
  intro m
  let Λ := deTurckInsertionCorrectionEndomorphism (I := I) (M := M) g gm g_bg
  let X := slotInsertEndoCc (I := I) (M := M) g 1 Λ
  let Y := reindexCoefficientInputSlots (I := I) (M := M) g 2 2
    (rsDomDomCongrSection (I := I) (M := M) g 2 2
      (Equiv.swap (0 : Fin 2) 1) X)
    (Equiv.swap (0 : Fin 2) 1)
  have hsum :
      (show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from
        (X + Y).toSection x) D =
      (show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from
        X.toSection x) D +
      (show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from
        Y.toSection x) D := rfl
  change Tensor0SSpace.toModel
      ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from
        ((deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g gm g_bg -
            deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g gm g) +
          (lieCorrectionZeroInsertion (I := I) (M := M) g gm g_bg -
            lieCorrectionZeroInsertion (I := I) (M := M) g gm g)).toSection x) D) m =
    Tensor0SSpace.toModel
      ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from
        (X + Y).toSection x) D) m
  rw [hsum, Tensor0SSpace.toModel_add, add_apply]
  rw [show
      (show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from
        ((deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g gm g_bg -
            deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g gm g) +
          (lieCorrectionZeroInsertion (I := I) (M := M) g gm g_bg -
            lieCorrectionZeroInsertion (I := I) (M := M) g gm g)).toSection x) D =
        (deTurckLieCovariantDerivativeInsertionFib (I := I) gm g_bg x D -
          deTurckLieCovariantDerivativeInsertionFib (I := I) gm g x D) +
        (lieCorrectionZeroInsertionFib (I := I) g gm g_bg x D -
          lieCorrectionZeroInsertionFib (I := I) g gm g x D) from rfl]
  rw [Tensor0SSpace.toModel_add, add_apply,
    Tensor0SSpace.toModel_sub, sub_apply,
    Tensor0SSpace.toModel_sub, sub_apply]
  rw [deTurckLieCovariantDerivativeInsertionFib_toModel (I := I) gm g_bg x D m,
    deTurckLieCovariantDerivativeInsertionFib_toModel (I := I) gm g x D m,
    lieCorrectionZeroInsertionFib_toModel (I := I) g gm g_bg x D m,
    lieCorrectionZeroInsertionFib_toModel (I := I) g gm g x D m]
  have hX :
      (show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from
        X.toSection x) D =
      slotInsertEndomorphism (I := I) (M := M) 2 0 x (Λ x) D := rfl
  rw [hX, slotInsertEndomorphism_apply_eval]
  have hY :
      (show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from
        Y.toSection x) D =
      reindexCoefficientInputSlotsFiber (I := I) 2 2 (Equiv.swap (0 : Fin 2) 1) x
        (show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from
          (rsDomDomCongrSection (I := I) (M := M) g 2 2
            (Equiv.swap (0 : Fin 2) 1) X).toSection x) D := rfl
  rw [hY, reindexCoefficientInputSlotsFiber_apply]
  rw [show
      (show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from
        (rsDomDomCongrSection (I := I) (M := M) g 2 2
          (Equiv.swap (0 : Fin 2) 1) X).toSection x) =
      (show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from
        tensorRSDomDomCongr (I := I) (M := M) (Equiv.swap (0 : Fin 2) 1)
          (X.toSection x)) from by
        rw [rsDomDomCongrSection_toSection]]
  rw [toModel_rsDomDomCongr_apply,
    ContinuousMultilinearMap.domDomCongr_apply]
  have hX' :
      (show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from
        X.toSection x)
        (Tensor0SSpace.ofModel
          (ContinuousMultilinearMap.domDomCongr
            (Equiv.swap (0 : Fin 2) 1) (Tensor0SSpace.toModel D))) =
      slotInsertEndomorphism (I := I) (M := M) 2 0 x (Λ x)
        (Tensor0SSpace.ofModel
          (ContinuousMultilinearMap.domDomCongr
            (Equiv.swap (0 : Fin 2) 1) (Tensor0SSpace.toModel D))) := rfl
  rw [hX', slotInsertEndomorphism_apply_eval,
    Tensor0SSpace.toModel_ofModel,
    ContinuousMultilinearMap.domDomCongr_apply]
  have harg :
      (fun k => Function.update
        (fun i => m ((Equiv.swap (0 : Fin 2) 1) i)) 0
        (tangentLinearMapToModel (Λ x)
          ((fun i => m ((Equiv.swap (0 : Fin 2) 1) i)) 0))
        ((Equiv.swap (0 : Fin 2) 1) k)) =
      Function.update m 1 (tangentLinearMapToModel (Λ x) (m 1)) := by
    funext k
    have hswap0 : (Equiv.swap (0 : Fin 2) 1) 0 = 1 :=
      Equiv.swap_apply_left 0 1
    have hswap1 : (Equiv.swap (0 : Fin 2) 1) 1 = 0 :=
      Equiv.swap_apply_right 0 1
    simp only [Function.update_apply]
    rw [hswap0, Equiv.swap_apply_self]
    have hcond : ((Equiv.swap (0 : Fin 2) 1) k = 0) = (k = 1) := by
      apply propext
      constructor
      · intro h
        have h2 := congrArg (Equiv.swap (0 : Fin 2) 1) h
        rwa [Equiv.swap_apply_self, hswap0] at h2
      · intro h
        rw [h, hswap1]
    simp only [hcond]
  rw [harg]
  have hΛ := deTurckInsertionCorrectionEndomorphism_apply (I := I) (M := M) g gm g_bg x
  dsimp only [Λ] at hΛ ⊢
  rw [hΛ]
  have hmodel_add (A B : TangentSpace I x →L[ℝ] TangentSpace I x) :
      tangentLinearMapToModel (A + B) =
        tangentLinearMapToModel A + tangentLinearMapToModel B := by
    apply ContinuousLinearMap.ext
    intro v
    simp only [tangentLinearMapToModel_apply, add_apply, map_add]
  have hmodel_sub (A B : TangentSpace I x →L[ℝ] TangentSpace I x) :
      tangentLinearMapToModel (A - B) =
        tangentLinearMapToModel A - tangentLinearMapToModel B := by
    apply ContinuousLinearMap.ext
    intro v
    simp only [tangentLinearMapToModel_apply, sub_apply, map_sub]
  rw [hmodel_add, hmodel_sub, hmodel_sub]
  simp only [add_apply,
    sub_apply,
    ContinuousMultilinearMap.map_update_add,
    ContinuousMultilinearMap.map_update_sub]
  simp only [sub_eq_add_neg, neg_add_rev]
  ac_rfl

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private theorem cometricRaiseSlot0Field_zero_sub
    (g : SmoothRiemannianMetric I M)
    (W W' : SmoothCcTensor g 0 2) :
    cometricRaiseSlot0Field (I := I) (M := M) g 0 (W - W') =
      cometricRaiseSlot0Field (I := I) (M := M) g 0 W -
        cometricRaiseSlot0Field (I := I) (M := M) g 0 W' := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  simp only [SmoothCcTensor.toSection_sub,
    cometricRaiseSlot0Field_toSection]
  rfl

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private theorem cometricRaiseSlot0Field_zero_add
    (g : SmoothRiemannianMetric I M)
    (W W' : SmoothCcTensor g 0 2) :
    cometricRaiseSlot0Field (I := I) (M := M) g 0 (W + W') =
      cometricRaiseSlot0Field (I := I) (M := M) g 0 W +
        cometricRaiseSlot0Field (I := I) (M := M) g 0 W' := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  simp only [SmoothCcTensor.toSection_add,
    cometricRaiseSlot0Field_toSection]
  rfl

omit [SigmaCompactSpace M] in
private theorem slotInsertEndoCc_zero_deTurckInsertionCorrectionEndomorphism
    (g gm g_bg : SmoothRiemannianMetric I M) :
    slotInsertEndoCc (I := I) (M := M) g 0
        (deTurckInsertionCorrectionEndomorphism (I := I) (M := M) g gm g_bg) =
      cometricRaiseSlot0Field (I := I) (M := M) g 0
        (deTurckVectorFieldCovariantDerivativeLoweredBase (I := I) (M := M) g gm g_bg -
          deTurckVectorFieldCovariantDerivativeLoweredBase (I := I) (M := M) g gm g) := by
  rw [deTurckInsertionCorrectionEndomorphism, slotInsertEndoCc_add, slotInsertEndoCc_sub]
  change (deTurckVectorFieldCovariantDerivativeEndomorphismInsert (I := I) (M := M) g gm g_bg -
      deTurckVectorFieldCovariantDerivativeEndomorphismInsert (I := I) (M := M) g gm g) +
    slotInsertEndoCc (I := I) (M := M) g 0
      (endoDiffSection (I := I) (M := M) g gm g_bg) = _
  rw [endoDiffSection, slotInsertEndoCc_sub,
    deTurckVectorFieldCovariantDerivativeEndomorphismInsert_eq_cometricRaise_lowered,
    deTurckVectorFieldCovariantDerivativeEndomorphismInsert_eq_cometricRaise_lowered,
    connectionDifferenceDeTurckVectorFieldInsert_eq_cometricRaise,
    connectionDifferenceDeTurckVectorFieldInsert_eq_cometricRaise]
  rw [deTurckVectorFieldCovariantDerivativeLowered_eq_add, deTurckVectorFieldCovariantDerivativeLowered_eq_add, cometricRaiseSlot0Field_zero_add, cometricRaiseSlot0Field_zero_add, cometricRaiseSlot0Field_zero_sub]
  module

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] in
private theorem deTurckVectorFieldCovector_backgroundDifference_sub
    (g g_bg gT gU : SmoothRiemannianMetric I M) :
    (deTurckVectorFieldCovector (I := I) (M := M) g gT g_bg -
        deTurckVectorFieldCovector (I := I) (M := M) g gT g) -
      (deTurckVectorFieldCovector (I := I) (M := M) g gU g_bg -
        deTurckVectorFieldCovector (I := I) (M := M) g gU g) =
      ccOperatorFieldComp (I := I) (M := M) g 0 3 1
        (reindexedPureTrace g gT 1 (Equiv.refl _) -
          reindexedPureTrace g gU 1 (Equiv.refl _))
        (metricLoweredConnectionDifferenceCoefficient (I := I) g g -
          metricLoweredConnectionDifferenceCoefficient (I := I) g g_bg) := by
  rw [deTurckVectorFieldCovector_sub_eq_reindexedPureTrace_ccOperatorFieldComp (I := I) (M := M) g gT g_bg g,
    deTurckVectorFieldCovector_sub_eq_reindexedPureTrace_ccOperatorFieldComp (I := I) (M := M) g gU g_bg g]
  rw [operatorFieldComposition_sub_left]

private theorem exists_deTurckVectorFieldCovector_backgroundDifference_pairing_second_order_bound
    (hDim : Module.finrank ℝ E = 3)
    (g g_bg : SmoothRiemannianMetric I M) :
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 ≤ C ∧
      ∀ (T U : SmoothCcTensor g 0 2)
        (gT gU : SmoothRiemannianMetric I M),
        (∀ (y : M) (v w : TangentSpace I y),
          gT.inner y v w =
            g.inner y v w +
              ccTensorBilinSymm (I := I) g T y v w) →
        (∀ (y : M) (v w : TangentSpace I y),
          gU.inner y v w =
            g.inner y v w +
              ccTensorBilinSymm (I := I) g U y v w) →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ ρ →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ ≤ ρ →
        covariantJetNormSq (I := I) (M := M) g 2
            ((deTurckVectorFieldCovector (I := I) (M := M) g gT g_bg -
                deTurckVectorFieldCovector (I := I) (M := M) g gT g) -
              (deTurckVectorFieldCovector (I := I) (M := M) g gU g_bg -
                deTurckVectorFieldCovector (I := I) (M := M) g gU g)) ≤
          (C * ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ)
            (T - U)‖) ^ 2 := by
  obtain ⟨Ca, hCa, happ⟩ :=
    exists_covariantJetNormSq_two_operatorFieldComposition_le (I := I) (M := M) hDim g 0 3 1
  obtain ⟨ρ, hρ, traceBounds⟩ := pureTrace_h2_bounds hDim g
  obtain ⟨Ct, _, _hCt, _, htrace, _⟩ := traceBounds 1
  let P : SmoothCcTensor g 0 3 :=
    metricLoweredConnectionDifferenceCoefficient (I := I) g g -
      metricLoweredConnectionDifferenceCoefficient (I := I) g g_bg
  let JP : ℝ := covariantJetNormSq (I := I) (M := M) g 2 P
  let K : ℝ := Ca * Ct ^ 2 * JP
  let C : ℝ := Real.sqrt K
  have hJP : 0 ≤ JP := by
    dsimp only [JP]
    exact covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g P
  have hK : 0 ≤ K := by
    dsimp only [K]
    exact mul_nonneg (mul_nonneg hCa (sq_nonneg _)) hJP
  have hCsq : C ^ 2 = K := by
    simpa only [C] using Real.sq_sqrt hK
  refine ⟨ρ, C, hρ, Real.sqrt_nonneg _, ?_⟩
  intro T U gT gU hTtie hUtie hTHs hUHs
  let N : ℝ :=
    ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (T - U)‖
  let Φ : SmoothCcTensor g 3 1 :=
    reindexedPureTrace g gT 1 (Equiv.refl _) -
      reindexedPureTrace g gU 1 (Equiv.refl _)
  have hΦ : covariantJetNormSq (I := I) (M := M) g 2 Φ ≤
      (Ct * N) ^ 2 := by
    dsimp only [Φ, N]
    rw [reindexedPureTrace_sub, covariantJetNormSq_reindexCoefficientInputSlots]
    exact htrace T U gT gU hTtie hUtie hTHs hUHs
  have hprod : Ca * covariantJetNormSq (I := I) (M := M) g 2 Φ * JP ≤
      Ca * (Ct * N) ^ 2 * JP :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hΦ hCa) hJP
  rw [deTurckVectorFieldCovector_backgroundDifference_sub (I := I) (M := M) g g_bg gT gU]
  change covariantJetNormSq (I := I) (M := M) g 2
      (ccOperatorFieldComp (I := I) (M := M) g 0 3 1 Φ P) ≤
    (C * N) ^ 2
  calc
    covariantJetNormSq (I := I) (M := M) g 2
        (ccOperatorFieldComp (I := I) (M := M) g 0 3 1 Φ P) ≤
      Ca * covariantJetNormSq (I := I) (M := M) g 2 Φ * JP := by
        simpa only [JP] using happ Φ P
    _ ≤ Ca * (Ct * N) ^ 2 * JP := hprod
    _ = (C * N) ^ 2 := by
      simp only [mul_pow, hCsq]
      dsimp only [K]
      ring

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private theorem deTurckVectorFieldCovariantDerivativeLoweredBase_backgroundDifference_eq
    (g g_bg gm : SmoothRiemannianMetric I M) :
    deTurckVectorFieldCovariantDerivativeLoweredBase (I := I) (M := M) g gm g_bg -
        deTurckVectorFieldCovariantDerivativeLoweredBase (I := I) (M := M) g gm g =
      domDomCongrSection (I := I) g (Equiv.swap (0 : Fin 2) 1)
        (covGrad (I := I) (M := M) g 0 1
          (deTurckVectorFieldCovector (I := I) (M := M) g gm g_bg -
            deTurckVectorFieldCovector (I := I) (M := M) g gm g)) := by
  simp only [deTurckVectorFieldCovariantDerivativeLoweredBase_eq_swap]
  rw [← domDomCongrSection_sub, ← covGrad_sub]

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private theorem deTurckVectorFieldCovariantDerivativeLoweredBase_backgroundDifference_sub
    (g g_bg gT gU : SmoothRiemannianMetric I M) :
    (deTurckVectorFieldCovariantDerivativeLoweredBase (I := I) (M := M) g gT g_bg -
        deTurckVectorFieldCovariantDerivativeLoweredBase (I := I) (M := M) g gT g) -
      (deTurckVectorFieldCovariantDerivativeLoweredBase (I := I) (M := M) g gU g_bg -
        deTurckVectorFieldCovariantDerivativeLoweredBase (I := I) (M := M) g gU g) =
      domDomCongrSection (I := I) g (Equiv.swap (0 : Fin 2) 1)
        (covGrad (I := I) (M := M) g 0 1
          ((deTurckVectorFieldCovector (I := I) (M := M) g gT g_bg -
              deTurckVectorFieldCovector (I := I) (M := M) g gT g) -
            (deTurckVectorFieldCovector (I := I) (M := M) g gU g_bg -
              deTurckVectorFieldCovector (I := I) (M := M) g gU g))) := by
  rw [deTurckVectorFieldCovariantDerivativeLoweredBase_backgroundDifference_eq (I := I) (M := M) g g_bg gT,
    deTurckVectorFieldCovariantDerivativeLoweredBase_backgroundDifference_eq (I := I) (M := M) g g_bg gU,
    ← domDomCongrSection_sub, ← covGrad_sub]

private theorem deTurckVectorFieldCovariantDerivativeLoweredBase_background_difference_jet_one_lipschitz_bound
    (hDim : Module.finrank ℝ E = 3)
    (g g_bg : SmoothRiemannianMetric I M) :
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 ≤ C ∧
      ∀ (T U : SmoothCcTensor g 0 2)
        (gT gU : SmoothRiemannianMetric I M),
        (∀ (y : M) (v w : TangentSpace I y),
          gT.inner y v w =
            g.inner y v w +
              ccTensorBilinSymm (I := I) g T y v w) →
        (∀ (y : M) (v w : TangentSpace I y),
          gU.inner y v w =
            g.inner y v w +
              ccTensorBilinSymm (I := I) g U y v w) →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ ρ →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ ≤ ρ →
        covariantJetNormSq (I := I) (M := M) g 1
            ((deTurckVectorFieldCovariantDerivativeLoweredBase (I := I) (M := M) g gT g_bg -
                deTurckVectorFieldCovariantDerivativeLoweredBase (I := I) (M := M) g gT g) -
              (deTurckVectorFieldCovariantDerivativeLoweredBase (I := I) (M := M) g gU g_bg -
                deTurckVectorFieldCovariantDerivativeLoweredBase (I := I) (M := M) g gU g)) ≤
          (C * ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ)
            (T - U)‖) ^ 2 := by
  obtain ⟨ρ, C, hρ, hC, hω⟩ :=
    exists_deTurckVectorFieldCovector_backgroundDifference_pairing_second_order_bound (I := I) (M := M) hDim g g_bg
  refine ⟨ρ, C, hρ, hC, ?_⟩
  intro T U gT gU hTtie hUtie hTHs hUHs
  rw [deTurckVectorFieldCovariantDerivativeLoweredBase_backgroundDifference_sub (I := I) (M := M) g g_bg gT gU,
    covariantJetNormSq_domDomCongrSection]
  exact (covariantJetNormSq_covGrad_le g 1
    ((deTurckVectorFieldCovector (I := I) (M := M) g gT g_bg -
        deTurckVectorFieldCovector (I := I) (M := M) g gT g) -
      (deTurckVectorFieldCovector (I := I) (M := M) g gU g_bg -
        deTurckVectorFieldCovector (I := I) (M := M) g gU g))).trans
    (hω T U gT gU hTtie hUtie hTHs hUHs)

theorem exists_deTurckLieInsertionCorrection_pairing_firstOrder_bound
    (hDim : Module.finrank ℝ E = 3)
    (g g_bg : SmoothRiemannianMetric I M) :
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 ≤ C ∧
      ∀ (T U : SmoothCcTensor g 0 2)
        (gT gU : SmoothRiemannianMetric I M),
        (∀ (y : M) (v w : TangentSpace I y),
          gT.inner y v w =
            g.inner y v w +
              ccTensorBilinSymm (I := I) g T y v w) →
        (∀ (y : M) (v w : TangentSpace I y),
          gU.inner y v w =
            g.inner y v w +
              ccTensorBilinSymm (I := I) g U y v w) →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ ρ →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ ≤ ρ →
        covariantJetNormSq (I := I) (M := M) g 1
            (((deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g gT g_bg -
                  deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g gT g) +
                (lieCorrectionZeroInsertion (I := I) (M := M) g gT g_bg -
                  lieCorrectionZeroInsertion (I := I) (M := M) g gT g)) -
              ((deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g gU g_bg -
                  deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g gU g) +
                (lieCorrectionZeroInsertion (I := I) (M := M) g gU g_bg -
                  lieCorrectionZeroInsertion (I := I) (M := M) g gU g))) ≤
          (C * ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ)
            (T - U)‖) ^ 2 := by
  obtain ⟨ρ, Ca, hρ, _hCa, hα⟩ :=
    deTurckVectorFieldCovariantDerivativeLoweredBase_background_difference_jet_one_lipschitz_bound (I := I) (M := M) hDim g g_bg
  let fr : ℝ := Module.finrank ℝ E
  let K : ℝ := 4 * fr * Ca ^ 2
  let C : ℝ := Real.sqrt K
  have hfr : 0 ≤ fr := by positivity
  have hK : 0 ≤ K := by
    dsimp only [K]
    exact mul_nonneg (mul_nonneg (by norm_num) hfr) (sq_nonneg _)
  have hCsq : C ^ 2 = K := by
    simpa only [C] using Real.sq_sqrt hK
  refine ⟨ρ, C, hρ, Real.sqrt_nonneg _, ?_⟩
  intro T U gT gU hTtie hUtie hTHs hUHs
  let N : ℝ :=
    ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (T - U)‖
  let ΛT := deTurckInsertionCorrectionEndomorphism (I := I) (M := M) g gT g_bg
  let ΛU := deTurckInsertionCorrectionEndomorphism (I := I) (M := M) g gU g_bg
  let AT : SmoothCcTensor g 0 2 :=
    deTurckVectorFieldCovariantDerivativeLoweredBase (I := I) (M := M) g gT g_bg -
      deTurckVectorFieldCovariantDerivativeLoweredBase (I := I) (M := M) g gT g
  let AU : SmoothCcTensor g 0 2 :=
    deTurckVectorFieldCovariantDerivativeLoweredBase (I := I) (M := M) g gU g_bg -
      deTurckVectorFieldCovariantDerivativeLoweredBase (I := I) (M := M) g gU g
  let FT : SmoothCcTensor g 2 2 :=
    (deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g gT g_bg -
        deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g gT g) +
      (lieCorrectionZeroInsertion (I := I) (M := M) g gT g_bg -
        lieCorrectionZeroInsertion (I := I) (M := M) g gT g)
  let FU : SmoothCcTensor g 2 2 :=
    (deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g gU g_bg -
        deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g gU g) +
      (lieCorrectionZeroInsertion (I := I) (M := M) g gU g_bg -
        lieCorrectionZeroInsertion (I := I) (M := M) g gU g)
  have hFT : FT = endomorphismInsertionPair (I := I) (M := M) g ΛT := by
    simpa only [FT, ΛT] using
      deTurckLieInsertionCorrection_eq_endomorphismInsertionPair (I := I) (M := M) g gT g_bg
  have hFU : FU = endomorphismInsertionPair (I := I) (M := M) g ΛU := by
    simpa only [FU, ΛU] using
      deTurckLieInsertionCorrection_eq_endomorphismInsertionPair (I := I) (M := M) g gU g_bg
  have hFsub : FT - FU =
      endomorphismInsertionPair (I := I) (M := M) g (ΛT - ΛU) := by
    rw [hFT, hFU, endomorphismInsertionPair_sub]
  have hslot :
      slotInsertEndoCc (I := I) (M := M) g 0 (ΛT - ΛU) =
        cometricRaiseSlot0Field (I := I) (M := M) g 0 (AT - AU) := by
    dsimp only [ΛT, ΛU, AT, AU]
    rw [slotInsertEndoCc_sub,
      slotInsertEndoCc_zero_deTurckInsertionCorrectionEndomorphism (I := I) (M := M) g gT g_bg,
      slotInsertEndoCc_zero_deTurckInsertionCorrectionEndomorphism (I := I) (M := M) g gU g_bg,
      ← cometricRaiseSlot0Field_zero_sub]
  have hslotJet : covariantJetNormSq (I := I) (M := M) g 1
      (slotInsertEndoCc (I := I) (M := M) g 0 (ΛT - ΛU)) =
        covariantJetNormSq (I := I) (M := M) g 1 (AT - AU) := by
    rw [hslot, DifferentialGeometry.Analysis.Sobolev.covariantJetNormSq_cometricRaiseSlot0Field]
  have hA : covariantJetNormSq (I := I) (M := M) g 1 (AT - AU) ≤
      (Ca * N) ^ 2 := by
    simpa only [AT, AU, N] using
      hα T U gT gU hTtie hUtie hTHs hUHs
  change covariantJetNormSq (I := I) (M := M) g 1 (FT - FU) ≤
    (C * N) ^ 2
  rw [hFsub]
  calc
    covariantJetNormSq (I := I) (M := M) g 1
        (endomorphismInsertionPair (I := I) (M := M) g (ΛT - ΛU)) ≤
      4 * fr * covariantJetNormSq (I := I) (M := M) g 1
        (slotInsertEndoCc (I := I) (M := M) g 0 (ΛT - ΛU)) := by
        simpa only [fr] using
          covariantJetNormSq_one_endomorphismInsertionPair_le (I := I) (M := M) g (ΛT - ΛU)
    _ = 4 * fr * covariantJetNormSq (I := I) (M := M) g 1 (AT - AU) := by
      rw [hslotJet]
    _ ≤ 4 * fr * (Ca * N) ^ 2 :=
      mul_le_mul_of_nonneg_left hA (mul_nonneg (by norm_num) hfr)
    _ = (C * N) ^ 2 := by
      simp only [mul_pow, hCsq]
      dsimp only [K]
      ring

theorem exists_lieCorrectionZeroMixedConnection_backgroundDifference_pairing_firstOrder_bound
    (hDim : Module.finrank ℝ E = 3)
    (g g_bg : SmoothRiemannianMetric I M) :
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 ≤ C ∧
      ∀ (T U : SmoothCcTensor g 0 2)
        (gT gU : SmoothRiemannianMetric I M),
        (∀ (x : M) (u v : TangentSpace I x),
          gT.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g T x u v) →
        (∀ (x : M) (u v : TangentSpace I x),
          gU.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g U x u v) →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ ρ →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ ≤ ρ →
        covariantJetNormSq (I := I) (M := M) g 1
            ((lieCorrectionZeroMixedConnection (I := I) (M := M) g gT g_bg -
                lieCorrectionZeroMixedConnection (I := I) (M := M) g gT g) -
              (lieCorrectionZeroMixedConnection (I := I) (M := M) g gU g_bg -
                lieCorrectionZeroMixedConnection (I := I) (M := M) g gU g)) ≤
          (C * ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ)
            (T - U)‖) ^ 2 := by
  obtain ⟨ρ, B0, B1, hρ, hB0, hB1, hmix⟩ :=
    exists_lieCorrectionZeroMixedConnection_backgroundDifference_jet_bound hDim g g_bg (Or.inl rfl)
  obtain ⟨Ch, hCh, hhs⟩ := hs2_low2 g 2
  refine ⟨min 1 ρ, (B0 + B1) * Ch, lt_min one_pos hρ, by positivity, ?_⟩
  intro T U gT gU hTtie hUtie hTHs hUHs
  have hT : covariantJetNormSq g 2 T ≤ Ch ^ 2 := by
    refine (hhs T).trans (pow_le_pow_left₀ (mul_nonneg hCh (norm_nonneg _)) ?_ 2)
    exact mul_le_of_le_one_right hCh (hTHs.trans (min_le_left _ _))
  have h := hmix gT gU T U hTtie hUtie (hTHs.trans (min_le_right _ _))
    (hUHs.trans (min_le_right _ _)) Ch (Ch * ‖ccTensorToHs g 2 (2 : ℝ) (T - U)‖)
    hCh (mul_nonneg hCh (norm_nonneg _)) hT (hhs (T - U))
  exact h.trans_eq (by ring)

theorem exists_deTurckLieCoefficient_backgroundDifference_pairing_firstOrder_bound
    (hDim : Module.finrank ℝ E = 3)
    (g gB : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀0 : 0 ≤ δ₀) (hδ₀ : δ₀ < 1) :
    ∃ ρ : ℝ, ∃ B0 : ℝ → ℝ → ℝ, ∃ B1 : ℝ → ℝ,
      0 < ρ ∧
      (∀ R A : ℝ, 0 ≤ B0 R A) ∧
      (∀ A : ℝ, 0 ≤ B1 A) ∧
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
          (ccTensorBilinSymm (I := I) g U) δU),
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ ρ →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ ≤ ρ →
        ∀ (R A D2 : ℝ), 0 ≤ R → 0 ≤ A → 0 ≤ D2 →
        covariantJetNormSq (I := I) (M := M) g 2 U ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 T ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 (T - U) ≤ D2 ^ 2 →
      let N := ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (T - U)‖
      covariantJetNormSq (I := I) (M := M) g 1
          (((deTurckLieCoeffField (I := I) (M := M) g gT gB +
                lieCorrectionZeroField (I := I) (M := M) g gT gB) -
              (deTurckLieCoeffField (I := I) (M := M) g gT g +
                lieCorrectionZeroField (I := I) (M := M) g gT g)) -
            ((deTurckLieCoeffField (I := I) (M := M) g gU gB +
                lieCorrectionZeroField (I := I) (M := M) g gU gB) -
              (deTurckLieCoeffField (I := I) (M := M) g gU g +
                lieCorrectionZeroField (I := I) (M := M) g gU g))) ≤
        (B0 R A * D2 + B1 A * N) ^ 2 := by
  obtain ⟨ρa, Ba0, Ba1, hρa, hBa0, hBa1, hDLa⟩ :=
    exists_deTurckLieConnectionDifferenceDerivCoeffField_background_difference_jet_one_difference_bound (I := I) (M := M) hDim g gB hδ₀0 hδ₀
  obtain ⟨ρb, Cb, hρb, hCb, hDLb⟩ :=
    exists_deTurckLieInsertionCorrection_pairing_firstOrder_bound (I := I) (M := M) hDim g gB
  obtain ⟨ρm, Cm, hρm, hCm, hAMix⟩ :=
    exists_lieCorrectionZeroMixedConnection_backgroundDifference_pairing_firstOrder_bound
      (I := I) (M := M) hDim g gB
  let ρ : ℝ := min ρa (min ρb ρm)
  let B1 : ℝ → ℝ := fun A => Ba1 A + Cb + Cm
  have hρ : 0 < ρ := lt_min hρa (lt_min hρb hρm)
  refine ⟨ρ, Ba0, B1, hρ, hBa0, fun A => add_nonneg (add_nonneg (hBa1 A) hCb) hCm, ?_⟩
  intro gT gU T U hT hU hTtie hUtie
    δT δU hδT_le hδT0 hδT hδU_le hδU0 hδU
    hTHs hUHs R A D2 hR hA hD2 hU2 hT3 hTU2
  dsimp only
  let N : ℝ :=
    ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (T - U)‖
  let S : ℝ := Ba0 R A * D2 + Ba1 A * N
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
  have hN : 0 ≤ N := norm_nonneg _
  have hS : 0 ≤ S := by
    dsimp only [S]
    exact add_nonneg (mul_nonneg (hBa0 R A) hD2)
      (mul_nonneg (hBa1 A) hN)
  have hTHsa : ‖ccTensorToHs (I := I) (M := M) g 2
      (2 : ℝ) T‖ ≤ ρa := hTHs.trans (min_le_left _ _)
  have hUHsa : ‖ccTensorToHs (I := I) (M := M) g 2
      (2 : ℝ) U‖ ≤ ρa := hUHs.trans (min_le_left _ _)
  have hTHsb : ‖ccTensorToHs (I := I) (M := M) g 2
      (2 : ℝ) T‖ ≤ ρb :=
    hTHs.trans (le_trans (min_le_right _ _) (min_le_left _ _))
  have hUHsb : ‖ccTensorToHs (I := I) (M := M) g 2
      (2 : ℝ) U‖ ≤ ρb :=
    hUHs.trans (le_trans (min_le_right _ _) (min_le_left _ _))
  have hTHsm : ‖ccTensorToHs (I := I) (M := M) g 2
      (2 : ℝ) T‖ ≤ ρm :=
    hTHs.trans (le_trans (min_le_right _ _) (min_le_right _ _))
  have hUHsm : ‖ccTensorToHs (I := I) (M := M) g 2
      (2 : ℝ) U‖ ≤ ρm :=
    hUHs.trans (le_trans (min_le_right _ _) (min_le_right _ _))
  have hX : covariantJetNormSq (I := I) (M := M) g 1 X ≤ S ^ 2 := by
    simpa only [X, S, N] using
      hDLa gT gU T U hT hU hTtie hUtie
        hδT_le hδT0 hδT hδU_le hδU0 hδU hTHsa hUHsa
        R A D2 hR hA hD2 hU2 hT3 hTU2
  have hY : covariantJetNormSq (I := I) (M := M) g 1 Y ≤ (Cb * N) ^ 2 := by
    simpa only [Y, N] using
      hDLb T U gT gU hTtie hUtie hTHsb hUHsb
  have hZ : covariantJetNormSq (I := I) (M := M) g 1 Z ≤ (Cm * N) ^ 2 := by
    simpa only [Z, N] using
      hAMix T U gT gU hTtie hUtie hTHsm hUHsm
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
  have hxy := covariantJetNormSq_add_le_sq g hS (mul_nonneg hCb hN) hX hY
  have hxyz := covariantJetNormSq_add_le_sq g
    (add_nonneg hS (mul_nonneg hCb hN)) (mul_nonneg hCm hN) hxy hZ
  exact hxyz.trans_eq (by dsimp only [B1, S]; ring)

end DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral
