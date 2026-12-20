/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Remainder.MoserTameBounds
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Coefficients.LowOrderJetBounds
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.Remainder.PrincipalTerm.TameBounds

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff BigOperators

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
open DifferentialGeometry.Integral.Connection
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.PDE.DeTurck.RicciLinearization
open DifferentialGeometry.Analysis.Spectral.DeTurck
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Analysis.Spectral.DeTurckCoefficients

variable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

theorem operatorFieldApplication_cap_hs_affine_le
    (g₀ : SmoothRiemannianMetric I M) (a : ℕ)
    (ha : max 2 (Module.finrank ℝ E / 2 * 2 + 1) ≤ a)
    (εC : ℝ) (hεC_nn : 0 ≤ εC) (Kc : ℕ → ℝ) (hKc_nn : ∀ i, 0 ≤ Kc i) :
    ∃ Cop : ℕ → ℝ, (∀ m, 0 ≤ Cop m) ∧
      ∀ {R₀ : ℝ}, 0 ≤ R₀ → ∀
        (C₂ : SmoothCcTensor g₀ (2 + 2) 2) (T₀ : SmoothCcTensor g₀ 0 2),
        ‖ccTensorToHs (I := I) (M := M) g₀ 2 ((a : ℝ) + 2) T₀‖ ≤ R₀ →
        (∀ x : M,
          riemannianFiberNormSq (I := I) (M := M) g₀ (2 + 2) 2 x
            (C₂.toSection x) ≤ εC ^ 2) →
        (∀ i : ℕ,
          ‖iteratedCovGrad (I := I) g₀ (2 + 2) 2 i C₂‖ ^ 2 ≤
            Kc i * (1 + ∑ j ∈ Finset.range (i + 2),
              ‖iteratedCovGrad (I := I) g₀ 0 2 j T₀‖ ^ 2)) →
        ∀ m : ℕ,
          ‖ccTensorToHs (I := I) (M := M) g₀ 2 (m : ℝ)
              (operatorFieldApply (I := I) (M := M) g₀ (2 + 2) 2 C₂
                (iteratedCovGrad (I := I) g₀ 0 2 2 T₀))‖ ≤
            εC * ‖ccTensorToHs (I := I) (M := M) g₀ 2 ((m : ℝ) + 2) T₀‖ +
              Cop m * (1 + R₀) *
                ‖ccTensorToHs (I := I) (M := M) g₀ 2 ((m : ℝ) + 1) T₀‖ := by
  classical
  obtain ⟨Clower, hCl_nn, hfam⟩ :=
    exists_coeffContraction_secondCovGrad_smallFibreCoeff_Hs_family_affine_le
      (I := I) (M := M) g₀ a ha εC hεC_nn Kc hKc_nn
  refine ⟨Clower, hCl_nn, ?_⟩
  intro R₀ hR₀ C₂ T₀ hball hsup hjets m
  have h := hfam hR₀ C₂ T₀ hball hsup hjets m T₀ ⟨0, rfl⟩
  have hshift : ‖ccTensorToHs (I := I) (M := M) g₀ 2 ((m + 1 : ℕ) : ℝ) T₀‖ =
      ‖ccTensorToHs (I := I) (M := M) g₀ 2 ((m : ℝ) + 1) T₀‖ :=
    ccTensorToHs_norm_order_congr (I := I) (M := M) g₀
      (by push_cast; ring) T₀
  rw [hshift] at h
  have hmul : εC * ‖ccTensorToHs (I := I) (M := M) g₀ 2 (m : ℝ)
        (rawTensorConnLapSmooth (I := I) g₀ 0 2 T₀)‖ ≤
      εC * ‖ccTensorToHs (I := I) (M := M) g₀ 2 ((m : ℝ) + 2) T₀‖ :=
    mul_le_mul_of_nonneg_left
      (ccTensorToHs_rawTensorConnLapSmooth_le
        (I := I) (M := M) g₀ (m : ℝ) T₀) hεC_nn
  exact le_trans h (add_le_add hmul (le_refl _))

theorem secondOrderCoefficientPath_jet_bound
    (g : SmoothRiemannianMetric I M) :
    ∃ Kk : ℕ → ℝ, (∀ i, 0 ≤ Kk i) ∧
      ∀ (T : SmoothCcTensor g 0 2)
        (_hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        {δ : ℝ} (_hδ0 : 0 ≤ δ) (_hδ_le : δ ≤ 1 / 3)
        (hδg : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ)
        (hδZ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g
            (0 : SmoothCcTensor g 0 2)) δ)
        (i : ℕ) (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 →
        covariantJetNormSq (I := I) (M := M) g i
            (rhsDecompositionTop (I := I) (M := M) g T hδg hδZ s +
              RicciDeTurckLowOrder.ricciDeTurckSelfTopOrderCoefficient (I := I) (M := M) g T hδg hδZ s -
              deTurckMetricPrincipalDefectTotal (I := I) (M := M) g g) ≤
          Kk i * (1 + ∑ j ∈ Finset.range (i + 1),
            ‖iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2) := by
  classical
  have h30 : (0 : ℝ) ≤ 1 / 3 := by norm_num
  have h31 : (1 / 3 : ℝ) < 1 := by norm_num
  obtain ⟨AL, SL, hL⟩ := HasMoserTameBounds.lieDecomposition2 (I := I) (M := M) g (δ₀ := 1 / 3) h30 h31
  obtain ⟨AP, SP, hP⟩ :=
    HasMoserTameBounds.deTurckMetricPrincipalDefectDifference (I := I) (M := M) g (δ₀ := 1 / 3) h30 h31
  obtain ⟨AR, SR, hR⟩ :=
    HasMoserTameBounds.ricciConnectionDifferenceTopOrderCoefficient (I := I) (M := M) g (δ₀ := 1 / 3) h30 h31
  refine ⟨fun i => |2 * (2 * (AL i + AP i) + 4 * AR i)|,
    fun i => abs_nonneg _, ?_⟩
  intro T hT δ hδ0 hδ_le hδg hδZ i s hs
  have hδ_lt : δ < 1 := lt_of_le_of_lt hδ_le h31
  have hs0 : (0 : ℝ) ≤ s := hs.1
  have hs1 : s ≤ 1 := hs.2
  have hTsup : ∀ x : M, riemannianFiberNormSq (I := I) (M := M) g 0 2 x
      (T.toSection x) ≤ ((Module.finrank ℝ E : ℝ) * (1 / 3)) ^ 2 := by
    intro x
    have h := riemannianFiberNormSq_ccTensor02Symm_zero_le_fibreSmall
      (I := I) (M := M) g h30 T hδ_le hδ0 hδg x
    change riemannianFiberNormSq (I := I) (M := M) g 0 2 x
      ((ccTensor02Symm (I := I) (M := M) g T).toSection x) ≤ _ at h
    rwa [ccTensor02Symm_eq_self (I := I) (M := M) g T hT] at h
  have hpert := metricPerturbationPath_isControlledMetricPerturbation (I := I) (M := M) g T hδ0 hδ_le hδ_lt hδg hδZ hTsup hs
  have hLw := hL T hTsup hδ0 hδ_le hδ_lt hδg hδZ hs
  have hPw := hP T (metricPerturbationPath (I := I) g T 0 hδg hδZ s)
    (convexPerturbation (I := I) g T 0 s) hpert
  have hRw := hR T hTsup (metricPerturbationPath (I := I) g T 0 hδg hδZ s)
    (convexPerturbation (I := I) g T 0 s) hpert
  have hAR : ∀ n, 0 ≤ AR n := fun n => HasMoserTameBounds.coefficient_nonneg (I := I) (M := M) hRw n
  have hSR : 0 ≤ SR := hRw.1
  have hRs : HasMoserTameBounds (I := I) (M := M) g T (fun n => 4 * AR n) (2 * SR)
      ((-2 * s : ℝ) • RicciDeTurckLowOrder.ricciConnectionDifferenceTopOrderCoefficient (I := I) (M := M) g
        (metricPerturbationPath (I := I) g T 0 hδg hδZ s) T) := by
    refine HasMoserTameBounds.mono (I := I) (M := M)
      (HasMoserTameBounds.smul (I := I) (M := M) (-2 * s : ℝ) hRw) (fun n => ?_) ?_
    · have hexp : (-2 * s : ℝ) ^ 2 = 4 * s ^ 2 := by ring
      rw [hexp]
      nlinarith [mul_nonneg (by nlinarith : (0 : ℝ) ≤ 1 - s ^ 2) (hAR n)]
    · rw [abs_mul, abs_of_nonneg hs0, show |(-2 : ℝ)| = 2 from by norm_num]
      nlinarith [hSR]
  have hfin := HasMoserTameBounds.add (I := I) (M := M)
    (HasMoserTameBounds.add (I := I) (M := M) hLw hPw) hRs
  rw [RicciDeTurckLowOrder.topKernel_eq (I := I) (M := M) g T hδg hδZ s]
  refine (hfin.2.2 i).trans ?_
  have hjetT : (0 : ℝ) ≤ covariantJetNormSq (I := I) (M := M) g i T :=
    covariantJetNormSq_nonneg (I := I) (M := M) (m := i) g T
  have hwin : covariantJetNormSq (I := I) (M := M) g i T =
      ∑ j ∈ Finset.range (i + 1), ‖iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2 := rfl
  rw [← hwin]
  exact mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith only [hjetT])

theorem secondOrderCoefficient_jet_tower_sharp
    (g g_bg : SmoothRiemannianMetric I M) :
    ∃ Kc : ℕ → ℝ, (∀ i, 0 ≤ Kc i) ∧
      ∀ (T : SmoothCcTensor g 0 2)
        (hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / 3)
        (hδg : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ)
        (hδZ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g
            (0 : SmoothCcTensor g 0 2)) δ)
        (i : ℕ),
          ‖iteratedCovGrad (I := I) g 4 2 i
              (lowerScaleActionCoefficients (I := I) (M := M) g g_bg T
                (lt_of_le_of_lt hδ_le (by norm_num)) hδg hδZ).secondOrderCoefficient‖ ^ 2 ≤
            Kc i * (1 + ∑ j ∈ Finset.range (i + 1),
              ‖iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2) := by
  classical
  obtain ⟨Kk, hKk_nn, hker⟩ := secondOrderCoefficientPath_jet_bound (I := I) (M := M) g
  refine ⟨Kk, hKk_nn, ?_⟩
  intro T hT δ hδ0 hδ_le hδg hδZ i
  have hδ_lt : δ < 1 := lt_of_le_of_lt hδ_le (by norm_num)
  have hSI : Set.uIcc (0 : ℝ) 1 ⊆ metricPerturbationPathDomain δ δ := by
    rw [Set.uIcc_of_le zero_le_one]
    exact Icc_subset_metricPerturbationPathDomain hδ_lt hδ_lt
  have he := pathIntegralCoeffField_add_sub g
    (Φ := rhsDecompositionTop g T hδg hδZ)
    (Ψ := RicciDeTurckLowOrder.ricciDeTurckSelfTopOrderCoefficient g T hδg hδZ)
    metricPerturbationPathDomain_isOpen hSI (rhsDecompositionTop_joint g T hδ_lt hδg hδZ)
    (RicciDeTurckLowOrder.selfTop_joint g T hδg hδZ) (deTurckMetricPrincipalDefectTotal g g)
  let X := (lowerScaleActionCoefficients g g_bg T hδ_lt hδg hδZ).secondOrderCoefficient
  have hsingle : ‖iteratedCovGrad g 4 2 i X‖ ^ 2 ≤ covariantJetNormSq g i X :=
    Finset.single_le_sum (f := fun q => ‖iteratedCovGrad g 4 2 q X‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_self i))
  refine hsingle.trans ((congrArg (covariantJetNormSq g i) he).le.trans ?_)
  apply pathIntegralCoeffField_jetL2_le g 4 2 (Finset.range (i + 1))
  exact hker T hT hδ0 hδ_le hδg hδZ i

/-- Any uniform pointwise bound on the principal coefficient controls the
whole action ladder. The lower order constant is independent of the H⁵ radius. -/
theorem secondOrderAction_ladder_of_fibre_bound
    (hDim : Module.finrank ℝ E = 3)
    (g g_bg : SmoothRiemannianMetric I M)
    {δ ε : ℝ} (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / 3) (hε : 0 ≤ ε) :
      ∃ Clower : ℕ → ℝ, (∀ m, 0 ≤ Clower m) ∧
      ∀ (T : SmoothCcTensor g 0 2)
        (hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        (hδg : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ)
        (hδZ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g
            (0 : SmoothCcTensor g 0 2)) δ)
        (_hcap : ∀ x : M, riemannianFiberNormSq g 4 2 x
          ((lowerScaleActionCoefficients g g_bg T (lt_of_le_of_lt hδ_le (by norm_num))
            hδg hδZ).secondOrderCoefficient.toSection x) ≤ ε ^ 2)
        (m : ℕ),
          ‖ccTensorToHs (I := I) (M := M) g 2 (m : ℝ)
              ((lowerScaleActionCoefficients (I := I) (M := M) g g_bg T
                (lt_of_le_of_lt hδ_le (by norm_num)) hδg hδZ).secondOrderAction
                  (I := I) (M := M) T)‖ ≤
            ε *
                ‖ccTensorToHs (I := I) (M := M) g 2 ((m : ℝ) + 2) T‖ +
              Clower m *
                (1 + ‖ccTensorToHs (I := I) (M := M) g 2 (5 : ℝ) T‖) *
                ‖ccTensorToHs (I := I) (M := M) g 2 ((m : ℝ) + 1) T‖ := by
  obtain ⟨Kc, hKc, htower⟩ := secondOrderCoefficient_jet_tower_sharp g g_bg
  obtain ⟨Cop, hCop, hop⟩ :=
    operatorFieldApplication_cap_hs_affine_le g 3 (by omega) ε hε Kc hKc
  refine ⟨Cop, hCop, ?_⟩
  intro T hT hδg hδZ hcap m
  let A := lowerScaleActionCoefficients g g_bg T (lt_of_le_of_lt hδ_le (by norm_num)) hδg hδZ
  have hball : ‖ccTensorToHs g 2 (((3 : ℕ) : ℝ) + 2) T‖ ≤ ‖ccTensorToHs g 2 (5 : ℝ) T‖ :=
    ccToHs_norm_mono g 2 (by norm_num) T
  refine hop (norm_nonneg _) A.secondOrderCoefficient T hball hcap ?_ m
  intro i
  exact (htower T hT hδ0 hδ_le hδg hδZ i).trans
    (mul_le_mul_of_nonneg_left (add_le_add (le_refl 1)
      (covariantJetNormSq_mono g (Nat.le_succ i) T)) (hKc i))

theorem secondOrderAction_ladder_affine
    (hDim : Module.finrank ℝ E = 3)
    (g g_bg : SmoothRiemannianMetric I M) :
    ∃ κ : ℝ, 0 ≤ κ ∧
      ∀ {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / 3),
      ∃ Clower : ℕ → ℝ, (∀ m, 0 ≤ Clower m) ∧
      ∀ (T : SmoothCcTensor g 0 2)
        (hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        (hδg : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ)
        (hδZ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g
            (0 : SmoothCcTensor g 0 2)) δ)
        (m : ℕ),
          ‖ccTensorToHs (I := I) (M := M) g 2 (m : ℝ)
              ((lowerScaleActionCoefficients (I := I) (M := M) g g_bg T
                (lt_of_le_of_lt hδ_le (by norm_num)) hδg hδZ).secondOrderAction
                  (I := I) (M := M) T)‖ ≤
            κ * (δ / (1 - δ) ^ 2) *
                ‖ccTensorToHs (I := I) (M := M) g 2 ((m : ℝ) + 2) T‖ +
              Clower m *
                (1 + ‖ccTensorToHs (I := I) (M := M) g 2 (5 : ℝ) T‖) *
                ‖ccTensorToHs (I := I) (M := M) g 2 ((m : ℝ) + 1) T‖ := by
  classical
  obtain ⟨K, hK, hsplit⟩ := lowData_split (I := I) (M := M) g g_bg
  refine ⟨K, hK, ?_⟩
  intro δ hδ0 hδ_le
  have hεC_nn : (0 : ℝ) ≤ K * (δ / (1 - δ) ^ 2) :=
    mul_nonneg hK (div_nonneg hδ0 (sq_nonneg _))
  obtain ⟨C, hC, hop⟩ := secondOrderAction_ladder_of_fibre_bound hDim g g_bg hδ0 hδ_le hεC_nn
  exact ⟨C, hC, fun T hT hδg hδZ => hop T hT hδg hδZ (hsplit T hT hδ_le hδ0 hδg hδZ).2⟩

theorem secondOrderAction_ladder_quadratic
    (hDim : Module.finrank ℝ E = 3)
    (g g_bg : SmoothRiemannianMetric I M) :
    ∃ κ : ℝ, 0 ≤ κ ∧
      ∀ {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / 3),
      ∃ Clower : ℝ → ℕ → ℝ, (∀ R m, 0 ≤ Clower R m) ∧
      ∀ (T : SmoothCcTensor g 0 2)
        (hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        (hδg : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ)
        (hδZ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g
            (0 : SmoothCcTensor g 0 2)) δ)
        {R : ℝ}
        (hR : ‖ccTensorToHs (I := I) (M := M) g 2 (5 : ℝ) T‖ ≤ R)
        (m : ℕ),
          ‖ccTensorToHs (I := I) (M := M) g 2 (m : ℝ)
              ((lowerScaleActionCoefficients (I := I) (M := M) g g_bg T
                (lt_of_le_of_lt hδ_le (by norm_num)) hδg hδZ).secondOrderAction
                  (I := I) (M := M) T)‖ ≤
            κ * (δ / (1 - δ) ^ 2) *
                ‖ccTensorToHs (I := I) (M := M) g 2 ((m : ℝ) + 2) T‖ +
              Clower R m *
                ‖ccTensorToHs (I := I) (M := M) g 2 ((m : ℝ) + 1) T‖ := by
  obtain ⟨K, hK, ha⟩ := secondOrderAction_ladder_affine hDim g g_bg
  refine ⟨K, hK, ?_⟩
  intro δ hδ0 hδ_le
  obtain ⟨C, hC, hop⟩ := ha hδ0 hδ_le
  refine ⟨fun R m => C m * (1 + |R|), fun R m => mul_nonneg (hC m) (by positivity), ?_⟩
  intro T hT hδg hδZ R hR m
  refine (hop T hT hδg hδZ m).trans (add_le_add (le_refl _) ?_)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (add_le_add (le_refl 1) (hR.trans (le_abs_self _))) (hC m)) (norm_nonneg _)

private theorem coeffCap
    (g₀ : SmoothRiemannianMetric I M) (b a : ℕ)
    (ha : Module.finrank ℝ E / 2 ≤ a) {R₀ : ℝ}
    (Kc : ℕ → ℝ) (hKc_nn : ∀ i, 0 ≤ Kc i) :
    ∃ Λ : ℝ, 0 ≤ Λ ∧
      ∀ (C : SmoothCcTensor g₀ b 2) (T₀ : SmoothCcTensor g₀ 0 2),
        ‖ccTensorToHs (I := I) (M := M) g₀ 2 ((a : ℝ) + 2) T₀‖ ≤ R₀ →
        (∀ i : ℕ,
          ‖iteratedCovGrad (I := I) g₀ b 2 i C‖ ^ 2 ≤
            Kc i * (1 + ∑ j ∈ Finset.range (i + 2),
              ‖iteratedCovGrad (I := I) g₀ 0 2 j T₀‖ ^ 2)) →
        ∀ x : M,
          riemannianFiberNormSq (I := I) (M := M) g₀ b 2 x (C.toSection x) ≤
            Λ ^ 2 := by
  classical
  obtain ⟨Csh, hCsh_nn, hCsh⟩ :=
    exists_riemannianFiberNorm_le_iteratedCovGrad_l2_jetSum_supercritical
      (I := I) (M := M) g₀ b 2
  obtain ⟨C2, hC2_nn, hC2⟩ :=
    hsJet_le
      (I := I) (M := M) g₀ 2 (a + 2)
  have hW_nn : (0 : ℝ) ≤ Csh ^ 2 * ∑ j ∈ Finset.range (Module.finrank ℝ E / 2 + 2),
      Kc j * (1 + (C2 * R₀) ^ 2) := by
    refine mul_nonneg (sq_nonneg _) (Finset.sum_nonneg (fun j _ => ?_))
    exact mul_nonneg (hKc_nn j) (by positivity)
  refine ⟨Real.sqrt (Csh ^ 2 * ∑ j ∈ Finset.range (Module.finrank ℝ E / 2 + 2),
      Kc j * (1 + (C2 * R₀) ^ 2)), Real.sqrt_nonneg _, ?_⟩
  intro C T₀ hball henv x
  rw [Real.sq_sqrt hW_nn]
  refine le_trans (hCsh C x) ?_
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun j hj => ?_)) (sq_nonneg _)
  have hjw : j < Module.finrank ℝ E / 2 + 2 := Finset.mem_range.mp hj
  refine le_trans (henv j) ?_
  refine mul_le_mul_of_nonneg_left ?_ (hKc_nn j)
  have hwin : ∑ l ∈ Finset.range (j + 2),
      ‖iteratedCovGrad (I := I) g₀ 0 2 l T₀‖ ^ 2 ≤
      ∑ l ∈ Finset.range (a + 2 + 1),
        ‖iteratedCovGrad (I := I) g₀ 0 2 l T₀‖ ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (fun l hl => Finset.mem_range.mpr
        (by have := Finset.mem_range.mp hl; omega))
      (fun l _ _ => sq_nonneg _)
  have hball_sq : ∑ l ∈ Finset.range (a + 2 + 1),
      ‖iteratedCovGrad (I := I) g₀ 0 2 l T₀‖ ^ 2 ≤ (C2 * R₀) ^ 2 := by
    have hnn : ∀ l ∈ Finset.range (a + 2 + 1),
        (0 : ℝ) ≤ ‖iteratedCovGrad (I := I) g₀ 0 2 l T₀‖ := fun l _ => norm_nonneg _
    have hsq_le : ∑ l ∈ Finset.range (a + 2 + 1),
        ‖iteratedCovGrad (I := I) g₀ 0 2 l T₀‖ ^ 2 ≤
        (∑ l ∈ Finset.range (a + 2 + 1),
          ‖iteratedCovGrad (I := I) g₀ 0 2 l T₀‖) ^ 2 := by
      have hstep : ∀ l ∈ Finset.range (a + 2 + 1),
          ‖iteratedCovGrad (I := I) g₀ 0 2 l T₀‖ ^ 2 ≤
            ‖iteratedCovGrad (I := I) g₀ 0 2 l T₀‖ *
              ∑ i ∈ Finset.range (a + 2 + 1),
                ‖iteratedCovGrad (I := I) g₀ 0 2 i T₀‖ := by
        intro l hl
        rw [sq]
        exact mul_le_mul_of_nonneg_left (Finset.single_le_sum hnn hl) (norm_nonneg _)
      refine le_trans (Finset.sum_le_sum hstep) ?_
      rw [← Finset.sum_mul, sq]
    refine le_trans hsq_le ?_
    have hcast : ‖ccTensorToHs (I := I) (M := M) g₀ 2 ((a + 2 : ℕ) : ℝ) T₀‖ =
        ‖ccTensorToHs (I := I) (M := M) g₀ 2 ((a : ℝ) + 2) T₀‖ :=
      ccTensorToHs_norm_order_congr (I := I) (M := M) g₀
        (by push_cast; ring) T₀
    have hjets := hC2 T₀
    rw [hcast] at hjets
    exact pow_le_pow_left₀ (Finset.sum_nonneg hnn)
      (le_trans hjets (mul_le_mul_of_nonneg_left hball hC2_nn)) 2
  linarith only [hwin, hball_sq]

theorem firstOrderAction_ladder
    (hDim : Module.finrank ℝ E = 3)
    (g g_bg : SmoothRiemannianMetric I M) (a : ℕ)
    (ha : 2 ≤ a) {R₀ : ℝ} (hR₀ : 0 ≤ R₀) :
    ∃ Clower : ℕ → ℝ, (∀ m, 0 ≤ Clower m) ∧
      ∀ {δ : ℝ} (_hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / 3)
        (T : SmoothCcTensor g 0 2)
        (_hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        (hδg : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ)
        (hδZ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g
            (0 : SmoothCcTensor g 0 2)) δ),
        ‖ccTensorToHs (I := I) (M := M) g 2 ((a : ℝ) + 2) T‖ ≤ R₀ →
        ∀ m : ℕ,
          ‖ccTensorToHs (I := I) (M := M) g 2 (m : ℝ)
              ((lowerScaleActionCoefficients (I := I) (M := M) g g_bg T
                (lt_of_le_of_lt hδ_le (by norm_num)) hδg hδZ).firstOrderAction
                  (I := I) (M := M) T)‖ ≤
            Clower m *
              ‖ccTensorToHs (I := I) (M := M) g 2 ((m : ℝ) + 1) T‖ := by
  classical
  obtain ⟨Kc0, hKc0_nn, htow0⟩ :=
    zeroOrderCoefficient_jet_tower_background (I := I) (M := M) hDim g g_bg a (by omega) hR₀
  obtain ⟨Kc1, hKc1_nn, htow1⟩ :=
    firstOrderCoefficient_jet_tower_background (I := I) (M := M) g g_bg a
  obtain ⟨Λ0, hΛ0_nn, hcap0⟩ :=
    coeffCap (I := I) (M := M) g 2 a (by omega) (R₀ := R₀) Kc0 hKc0_nn
  obtain ⟨Λ1, hΛ1_nn, hcap1⟩ :=
    coeffCap (I := I) (M := M) g 3 a (by omega) (R₀ := R₀) Kc1 hKc1_nn
  obtain ⟨Cm0, hCm0_nn, heng0⟩ :=
    exists_coeffAction_iteratedCovGrad_l2_coeffJetEnvelope_dataJetWindow_le
      (I := I) (M := M) g a (by omega) hR₀ Kc0 hKc0_nn Λ0 hΛ0_nn
  obtain ⟨Cm1, hCm1_nn, heng1⟩ :=
    exists_coeffAction_iteratedCovGrad_l2_coeffJetEnvelope_dataJetWindow_le
      (I := I) (M := M) g a (by omega) hR₀ Kc1 hKc1_nn Λ1 hΛ1_nn
  choose Chs hChs_nn hhs using fun n : ℕ =>
    hs_le_jet (I := I) (M := M) g 2 n
  choose Cjet hCjet_nn hjet using fun n : ℕ =>
    hsJet_le (I := I) (M := M) g 2 n
  refine ⟨fun m => Chs m * (∑ q ∈ Finset.range (m + 1), (Cm0 q + Cm1 q)) *
      Cjet (m + 1),
    fun m => mul_nonneg (mul_nonneg (hChs_nn m)
      (Finset.sum_nonneg (fun q _ => add_nonneg (hCm0_nn q) (hCm1_nn q))))
      (hCjet_nn _), ?_⟩
  intro δ hδ0 hδ_le T hT hδg hδZ hball m
  obtain ⟨A, hAdef, hc0jet, hc1jet⟩ :
      ∃ A : LowerScaleActionCoefficients g,
        lowerScaleActionCoefficients (I := I) (M := M) g g_bg T
            (lt_of_le_of_lt hδ_le (by norm_num)) hδg hδZ = A ∧
          (∀ i : ℕ,
            ‖iteratedCovGrad (I := I) g 2 2 i A.zeroOrderCoefficient‖ ^ 2 ≤
              Kc0 i * (1 + ∑ j ∈ Finset.range (i + 2),
                ‖iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2)) ∧
          (∀ i : ℕ,
            ‖iteratedCovGrad (I := I) g 3 2 i A.firstOrderCoefficient‖ ^ 2 ≤
              Kc1 i * (1 + ∑ j ∈ Finset.range (i + 2),
                ‖iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2)) :=
    ⟨lowerScaleActionCoefficients (I := I) (M := M) g g_bg T
        (lt_of_le_of_lt hδ_le (by norm_num)) hδg hδZ, rfl,
      htow0 T hT hδ0 hδ_le hδg hδZ hball,
      htow1 T hT hδ0 hδ_le hδg hδZ hball⟩
  rw [hAdef]
  clear hAdef
  have hq : ∀ q : ℕ,
      ‖iteratedCovGrad (I := I) g 0 2 q (A.firstOrderAction (I := I) (M := M) T)‖ ≤
        (Cm0 q + Cm1 q) * Real.sqrt (∑ i ∈ Finset.range (q + 1 + 1),
          ‖iteratedCovGrad (I := I) g 0 2 i T‖ ^ 2) := by
    intro q
    have h0 := heng0 0 (by norm_num) A.zeroOrderCoefficient T hball
      (hcap0 A.zeroOrderCoefficient T hball hc0jet) hc0jet q
    have h1 := heng1 1 (by norm_num) A.firstOrderCoefficient T hball
      (hcap1 A.firstOrderCoefficient T hball hc1jet) hc1jet q
    have hsplitTerm : A.firstOrderAction (I := I) (M := M) T =
        operatorFieldApply (I := I) (M := M) g 2 2 A.zeroOrderCoefficient T +
          operatorFieldApply (I := I) (M := M) g 3 2 A.firstOrderCoefficient
            (iteratedCovGrad (I := I) g 0 2 1 T) := rfl
    rw [hsplitTerm, iteratedCovGrad_add, add_mul]
    exact le_trans (norm_add_le _ _) (add_le_add h0 h1)
  have hwin : ∀ q ∈ Finset.range (m + 1),
      Real.sqrt (∑ i ∈ Finset.range (q + 1 + 1),
          ‖iteratedCovGrad (I := I) g 0 2 i T‖ ^ 2) ≤
        Cjet (m + 1) * ‖ccTensorToHs (I := I) (M := M) g 2
          ((m + 1 : ℕ) : ℝ) T‖ := by
    intro q hq'
    have hqm : q ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq')
    refine le_trans (sqrt_finset_sum_sq_le_sum _ _ (fun i _ => norm_nonneg _)) ?_
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg
      (fun i hi => Finset.mem_range.mpr
        (by have := Finset.mem_range.mp hi; omega))
      (fun i _ _ => norm_nonneg _)) (hjet (m + 1) T)
  refine le_trans (hhs m (A.firstOrderAction (I := I) (M := M) T)) ?_
  have hsum : ∑ q ∈ Finset.range (m + 1),
      ‖iteratedCovGrad (I := I) g 0 2 q (A.firstOrderAction (I := I) (M := M) T)‖ ≤
      (∑ q ∈ Finset.range (m + 1), (Cm0 q + Cm1 q)) *
        (Cjet (m + 1) * ‖ccTensorToHs (I := I) (M := M) g 2
          ((m + 1 : ℕ) : ℝ) T‖) := by
    refine le_trans (Finset.sum_le_sum (fun q hq' =>
      le_trans (hq q) (mul_le_mul_of_nonneg_left (hwin q hq')
        (add_nonneg (hCm0_nn q) (hCm1_nn q))))) (le_of_eq ?_)
    rw [Finset.sum_mul]
  have hcast : ‖ccTensorToHs (I := I) (M := M) g 2 ((m + 1 : ℕ) : ℝ) T‖ =
      ‖ccTensorToHs (I := I) (M := M) g 2 ((m : ℝ) + 1) T‖ :=
    ccTensorToHs_norm_order_congr (I := I) (M := M) g
      (by push_cast; ring) T
  rw [← hcast]
  refine le_trans (mul_le_mul_of_nonneg_left hsum (hChs_nn m)) (le_of_eq (by ring))

theorem firstOrderAction_ladder_quadratic
    (hDim : Module.finrank ℝ E = 3)
    (g g_bg : SmoothRiemannianMetric I M) :
    ∃ Clower : ℝ → ℕ → ℝ, (∀ R m, 0 ≤ Clower R m) ∧
      ∀ {δ : ℝ} (_hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / 3)
        (T : SmoothCcTensor g 0 2)
        (_hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        (hδg : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ)
        (hδZ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g
            (0 : SmoothCcTensor g 0 2)) δ)
        {R : ℝ}
        (_hR : ‖ccTensorToHs (I := I) (M := M) g 2 (4 : ℝ) T‖ ≤ R)
        (m : ℕ),
          ‖ccTensorToHs (I := I) (M := M) g 2 (m : ℝ)
              ((lowerScaleActionCoefficients (I := I) (M := M) g g_bg T
                (lt_of_le_of_lt hδ_le (by norm_num)) hδg hδZ).firstOrderAction
                  (I := I) (M := M) T)‖ ≤
            Clower R m *
              ‖ccTensorToHs (I := I) (M := M) g 2 ((m : ℝ) + 1) T‖ := by
  classical
  choose C hC_nn hC using fun R : ℝ =>
    firstOrderAction_ladder (I := I) (M := M) hDim g g_bg 2 le_rfl
      (R₀ := |R|) (abs_nonneg R)
  refine ⟨C, hC_nn, ?_⟩
  intro δ hδ0 hδ_le T hT hδg hδZ R hR m
  refine hC R hδ0 hδ_le T hT hδg hδZ ?_ m
  refine le_trans (le_of_eq ?_) (le_trans hR (le_abs_self R))
  exact ccTensorToHs_norm_order_congr (I := I) (M := M) g
    (by push_cast; norm_num) T

def HasDeTurckRemainderAllOrderLadderBound (g g_bg : SmoothRiemannianMetric I M) (κ : ℝ) : Prop :=
  0 ≤ κ ∧
    ∀ {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / 3),
      ∃ Clower : ℝ → ℕ → ℝ, (∀ R m, 0 ≤ Clower R m) ∧
      ∀ (T : SmoothCcTensor g 0 2)
        (hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        (hδg : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ)
        (hδZ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g
            (0 : SmoothCcTensor g 0 2)) δ)
        {R : ℝ}
        (hR : ‖ccTensorToHs (I := I) (M := M) g 2 (5 : ℝ) T‖ ≤ R)
        (m : ℕ),
          ‖ccTensorToHs (I := I) (M := M) g 2 (m : ℝ)
              (deTurckSmoothRemainder (I := I) g g_bg T
                  (lt_of_le_of_lt hδ_le (by norm_num)) hδg -
                deTurckSmoothRemainder (I := I) g g_bg
                  (0 : SmoothCcTensor g 0 2)
                  (lt_of_le_of_lt hδ_le (by norm_num)) hδZ)‖ ≤
            κ * (δ / (1 - δ) ^ 2) *
                ‖ccTensorToHs (I := I) (M := M) g 2
                  ((m : ℝ) + 2) T‖ +
              Clower R m *
                ‖ccTensorToHs (I := I) (M := M) g 2
                  ((m : ℝ) + 1) T‖

theorem exists_deTurck_remainder_all_order_ladder_bound_parameters
    (hDim : Module.finrank ℝ E = 3)
    (g g_bg : SmoothRiemannianMetric I M) :
    ∃ κ : ℝ, HasDeTurckRemainderAllOrderLadderBound (I := I) (M := M) g g_bg κ := by
  classical
  obtain ⟨κ, hκ, h2⟩ := secondOrderAction_ladder_quadratic (I := I) (M := M) hDim g g_bg
  obtain ⟨C1low, hC1low_nn, h1⟩ := firstOrderAction_ladder_quadratic (I := I) (M := M) hDim g g_bg
  obtain ⟨_, _, hsplit⟩ := lowData_split (I := I) (M := M) g g_bg
  refine ⟨κ, hκ, ?_⟩
  intro δ hδ0 hδ_le
  obtain ⟨C2low, hC2low_nn, h2δ⟩ := h2 hδ0 hδ_le
  refine ⟨fun R m => C2low R m + C1low R m,
    fun R m => add_nonneg (hC2low_nn R m) (hC1low_nn R m), ?_⟩
  intro T hT hδg hδZ R hR m
  have hR4 : ‖ccTensorToHs (I := I) (M := M) g 2 (4 : ℝ) T‖ ≤ R :=
    le_trans (ccToHs_norm_mono (I := I) (M := M) g 2 (by norm_num) T) hR
  rw [(hsplit T hT hδ_le hδ0 hδg hδZ).1, ccTensorToHs_add]
  refine le_trans (norm_add_le _ _) ?_
  exact le_trans
    (add_le_add (h2δ T hT hδg hδZ hR m)
      (h1 hδ0 hδ_le T hT hδg hδZ hR4 m))
    (le_of_eq (by ring))

theorem n_diff_hm_rung
    (hDim : Module.finrank ℝ E = 3)
    (g₀ g_bg : SmoothRiemannianMetric I M) (a : ℕ)
    (ha : 3 ≤ a) {R₀ : ℝ} (_hR₀ : 0 ≤ R₀) :
    ∃ κ : ℝ, 0 ≤ κ ∧
      ∀ {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / 3),
      ∃ Clower : ℕ → ℝ, (∀ m, 0 ≤ Clower m) ∧
      ∀ (T : SmoothCcTensor g₀ 0 2)
        (hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g₀ T x u v =
            ccTensorBilin (I := I) g₀ T x v u)
        (hδg : gFibreOpBound (I := I) (M := M) g₀
          (ccTensorBilinSymm (I := I) g₀ T) δ)
        (hδZ : gFibreOpBound (I := I) (M := M) g₀
          (ccTensorBilinSymm (I := I) g₀
            (0 : SmoothCcTensor g₀ 0 2)) δ),
        ‖ccTensorToHs (I := I) (M := M) g₀ 2 ((a : ℝ) + 2) T‖ ≤ R₀ →
        ∀ m : ℕ,
          ‖ccTensorToHs (I := I) (M := M) g₀ 2 (m : ℝ)
              (deTurckSmoothRemainder (I := I) g₀ g_bg T
                  (lt_of_le_of_lt hδ_le (by norm_num)) hδg -
                deTurckSmoothRemainder (I := I) g₀ g_bg
                  (0 : SmoothCcTensor g₀ 0 2)
                  (lt_of_le_of_lt hδ_le (by norm_num)) hδZ)‖ ≤
            κ * (δ / (1 - δ) ^ 2) *
                ‖ccTensorToHs (I := I) (M := M) g₀ 2 ((m : ℝ) + 2) T‖ +
              Clower m *
                ‖ccTensorToHs (I := I) (M := M) g₀ 2 ((m : ℝ) + 1) T‖ := by
  obtain ⟨κ, hκ, hbound⟩ :=
    exists_deTurck_remainder_all_order_ladder_bound_parameters (I := I) (M := M) hDim g₀ g_bg
  refine ⟨κ, hκ, ?_⟩
  intro δ hδ0 hδ_le
  obtain ⟨C, hC, h⟩ := hbound hδ0 hδ_le
  refine ⟨C R₀, hC R₀, ?_⟩
  intro T hT hδg hδZ hball m
  refine h T hT hδg hδZ ?_ m
  refine (ccToHs_norm_mono (I := I) (M := M) g₀ 2 ?_ T).trans hball
  have h3 : (3 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  linarith

end DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

end
