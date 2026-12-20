/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.MetricPrincipalDefect.Deviation
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Coefficients.ConnectionJetBounds
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.PrincipalOperator.SmoothCoreIdentification
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.TensorHilbert.DeTurckVectorField.EndomorphismInsertion.TopOrderSeparation
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.LowerScale
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.SecondOrder

/-! # Lipschitz bound for the second-order Ricci–DeTurck coefficient

Along the radial metric path all three terms of the kernel are evaluated
on the same two perturbations. Their difference is controlled before
integration by the triangle inequality for the H² jet.
-/

open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.TensorMetric
  (riemannianFiberNormSq)

noncomputable section

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Connection
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert
open DifferentialGeometry.PDE.DeTurck.RicciLinearization
open DifferentialGeometry.Analysis.Spectral.DeTurck
open DifferentialGeometry.Analysis.Spectral.MetricRealization

variable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E :=
  FiniteDimensional.complete ℝ E

private def liePrincipal (g gm : SmoothRiemannianMetric I M)
    (T : SmoothCcTensor g 0 2) : SmoothCcTensor g 4 2 :=
  ∑ i : Fin 3, lieDecompositionEps i • curvatureDecompositionMonomialCoeffField g gm
    (ccTensorUnitValueSection g (ccTensor02Symm g T))
    (ccTensorUnitValueSection_contMDiff g (ccTensor02Symm g T)) (lieDecompositionQ i)

private theorem liePrincipal_pair_lip
    (hDim : Module.finrank ℝ E = 3) (g : SmoothRiemannianMetric I M) :
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 ≤ C ∧
      ∀ (T U : SmoothCcTensor g 0 2)
        (gT gU : SmoothRiemannianMetric I M),
        (∀ (y : M) (v w : TangentSpace I y),
          gT.inner y v w =
            g.inner y v w +
              ccTensorBilinSymm g T y v w) →
        (∀ (y : M) (v w : TangentSpace I y),
          gU.inner y v w =
            g.inner y v w +
              ccTensorBilinSymm g U y v w) →
        ‖ccTensorToHs g 2 (2 : ℝ) T‖ ≤ ρ →
        ‖ccTensorToHs g 2 (2 : ℝ) U‖ ≤ ρ →
        covariantJetNormSq g 2 (liePrincipal g gT T - liePrincipal g gU U) ≤
          (C * ‖ccTensorToHs g 2 2 (T - U)‖) ^ 2 := by
  obtain ⟨Λ, hΛ, hj⟩ := metricCovDerivNorm_bddOn_le isCompact_univ 3 g g
  obtain ⟨ρ, K, hρ, hK, hmono⟩ := curvMono_h2_lip_uniform hDim g hΛ
  obtain ⟨D, hD, hhs⟩ := hs2_low2 g 2
  refine ⟨ρ, 3 * K * (D * ρ + D), hρ, by positivity, ?_⟩
  intro T U gT gU ht hu hT hU
  let N := ‖ccTensorToHs g 2 2 (T - U)‖
  have hN : 0 ≤ N := norm_nonneg _
  have hS : covariantJetNormSq g 2 (ccTensor02Symm g T) ≤ (D * ρ) ^ 2 :=
    (covariantJetNormSq_tensorSymmetrization_le g 2 T).trans
      ((hhs T).trans (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hT hD) 2))
  have hd : covariantJetNormSq g 2 (ccTensor02Symm g T - ccTensor02Symm g U) ≤ (D * N) ^ 2 := by
    rw [← ccTensor02Symm_sub]
    exact (covariantJetNormSq_tensorSymmetrization_le g 2 _).trans (hhs _)
  unfold liePrincipal
  rw [← Finset.sum_sub_distrib]
  refine (covariantJetNormSq_sum_le_card_sq g 2 _ _
    (K := (K * (D * ρ * N + D * N)) ^ 2) ?_).trans_eq ?_
  · intro i _
    have heps : lieDecompositionEps i ^ 2 = (1 : ℝ) := by
      fin_cases i <;> norm_num [lieDecompositionEps]
    rw [← smul_sub, covariantJetNormSq_smul, heps, one_mul]
    exact hmono g (.refl _ g hΛ) hj T U gT gU ht hu hT hU _ _
      (lieDecompositionQ i) (D * ρ) (D * N) (by positivity) (by positivity) hS hd
  · simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat, N]
    ring

omit [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
private theorem lieDecomposition2_radial (g : SmoothRiemannianMetric I M)
    (T : SmoothCcTensor g 0 2) {δ : ℝ} (hT : gFibreOpBound g (ccTensorBilinSymm g T) δ)
    (hZ : gFibreOpBound g (ccTensorBilinSymm g 0) δ) (s : ℝ) :
    lieDecomposition2 g T hT hZ s =
      liePrincipal g (metricPerturbationPath g T 0 hT hZ s) (s • T) := by
  rw [lieDecomposition2, deTurckLieCovariantDerivativeDecompositionC2Family_eq_ccTensor02Symm_weight]
  simp only [liePrincipal, Fin.sum_univ_three, ccTensor02Symm_smul,
    curvatureDecompositionMonomialCoeffField_unitValue_smul]
  module

omit [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
private theorem ricciTop_radial (g gm : SmoothRiemannianMetric I M)
    (T : SmoothCcTensor g 0 2) (s : ℝ) :
    (-2 * s : ℝ) • RicciDeTurckLowOrder.ricciConnectionDifferenceTopOrderCoefficient g gm T =
      (-2 : ℝ) • RicciDeTurckLowOrder.ricciConnectionDifferenceTopOrderCoefficient g gm (s • T) := by
  rw [RicciDeTurckLowOrder.ricciConnectionDifferenceTopOrderCoefficient,
    RicciDeTurckLowOrder.ricciConnectionDifferenceTopOrderCoefficient,
    ricciConnectionDifferenceDerivativeTransposedCoefficient_smul,
    operatorFieldComposition_smul_left, smul_smul]

private theorem kernel_pair_alg
    {V : Type*} [AddCommGroup V]
    (AT BT AU BU K LT PT RT LU PU RU : V)
    (hT : AT + BT - K = LT + (PT - K) + RT)
    (hU : AU + BU - K = LU + (PU - K) + RU) :
    (AT + BT) - (AU + BU) =
      (LT - LU) + (PT - PU) + (RT - RU) := by
  calc
    (AT + BT) - (AU + BU) =
        (AT + BT - K) - (AU + BU - K) := by abel
    _ = (LT + (PT - K) + RT) -
        (LU + (PU - K) + RU) := by rw [hT, hU]
    _ = (LT - LU) + (PT - PU) + (RT - RU) := by abel

private theorem metricPrincipalDefect_pair_lip
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 ≤ C ∧
      ∀ (T U : SmoothCcTensor g 0 2)
        (gT gU : SmoothRiemannianMetric I M),
        (∀ (y : M) (v w : TangentSpace I y),
          gT.inner y v w =
            g.inner y v w + ccTensorBilinSymm g T y v w) →
        (∀ (y : M) (v w : TangentSpace I y),
          gU.inner y v w =
            g.inner y v w + ccTensorBilinSymm g U y v w) →
        ‖ccTensorToHs g 2 (2 : ℝ) T‖ ≤ ρ →
        ‖ccTensorToHs g 2 (2 : ℝ) U‖ ≤ ρ →
        covariantJetNormSq g 2
            (deTurckMetricPrincipalDefectTotal g gT -
              deTurckMetricPrincipalDefectTotal g gU) ≤
          (C * ‖ccTensorToHs g 2 (2 : ℝ)
            (T - U)‖) ^ 2 := by
  obtain ⟨ρ, hρ, htrace⟩ := pureTrace_h2_bounds hDim g
  obtain ⟨Ct, _, hCt, _, ht⟩ := htrace 2
  refine ⟨ρ, 5 * Ct, hρ, by positivity, ?_⟩
  intro T U gT gU hTtie hUtie hT hU
  refine (principalDefect_sub_covariantJetNormSq_le_trace_sub g gT gU 2).trans ?_
  exact (mul_le_mul_of_nonneg_left
    (ht.sub_le T U gT gU hTtie hUtie hT hU) (by norm_num : (0 : ℝ) ≤ 25)).trans_eq (by ring)

private noncomputable def secondOrderCoefficientPathKernel
    (g : SmoothRiemannianMetric I M)
    (T : SmoothCcTensor g 0 2) {δ : ℝ}
    (hTδ : gFibreOpBound g
      (ccTensorBilinSymm g T) δ)
    (hZδ : gFibreOpBound g
      (ccTensorBilinSymm g
        (0 : SmoothCcTensor g 0 2)) δ) :
    ℝ → SmoothCcTensor g 4 2 :=
  fun s =>
    rhsDecompositionTop g T hTδ hZδ s +
      RicciDeTurckLowOrder.ricciDeTurckSelfTopOrderCoefficient g T hTδ hZδ s

private theorem secondOrderCoefficientPathKernel_joint
    (g : SmoothRiemannianMetric I M)
    (T : SmoothCcTensor g 0 2) {δ : ℝ}
    (hδlt : δ < 1)
    (hTδ : gFibreOpBound g
      (ccTensorBilinSymm g T) δ)
    (hZδ : gFibreOpBound g
      (ccTensorBilinSymm g
        (0 : SmoothCcTensor g 0 2)) δ) :
    JointlySmoothCcTensorFamily g 4 2 (metricPerturbationPathDomain δ δ)
      (secondOrderCoefficientPathKernel g T hTδ hZδ) := by
  exact JointlySmoothCcTensorFamily.add g
    (rhsDecompositionTop_joint
      g T hδlt hTδ hZδ)
    (RicciDeTurckLowOrder.selfTop_joint
      g T hTδ hZδ)

omit [I.Boundaryless] [BoundarylessManifold I M] in
omit [SigmaCompactSpace M] in
private theorem secondOrderCoefficientPathKernel_pair_eq
    (g : SmoothRiemannianMetric I M)
    (T U : SmoothCcTensor g 0 2) {δ : ℝ}
    (hTδ : gFibreOpBound g
      (ccTensorBilinSymm g T) δ)
    (hUδ : gFibreOpBound g
      (ccTensorBilinSymm g U) δ)
    (hZδ : gFibreOpBound g
      (ccTensorBilinSymm g
        (0 : SmoothCcTensor g 0 2)) δ)
    (s : ℝ) :
    let gmT := metricPerturbationPath g T 0 hTδ hZδ s
    let gmU := metricPerturbationPath g U 0 hUδ hZδ s
    secondOrderCoefficientPathKernel g T hTδ hZδ s -
        secondOrderCoefficientPathKernel g U hUδ hZδ s =
      (lieDecomposition2 g T hTδ hZδ s -
          lieDecomposition2 g U hUδ hZδ s) +
        (deTurckMetricPrincipalDefectTotal g gmT -
          deTurckMetricPrincipalDefectTotal g gmU) +
        ((-2 * s : ℝ) •
            RicciDeTurckLowOrder.ricciConnectionDifferenceTopOrderCoefficient g gmT T -
          (-2 * s : ℝ) •
            RicciDeTurckLowOrder.ricciConnectionDifferenceTopOrderCoefficient g gmU U) := by
  dsimp only
  apply kernel_pair_alg
    (K := deTurckMetricPrincipalDefectTotal g g)
  · exact RicciDeTurckLowOrder.topKernel_eq
      g T hTδ hZδ s
  · exact RicciDeTurckLowOrder.topKernel_eq
      g U hUδ hZδ s

noncomputable def secondOrderCoefficientDifference
    (g : SmoothRiemannianMetric I M)
    (T U : SmoothCcTensor g 0 2) {δ : ℝ}
    (hδlt : δ < 1)
    (hTδ : gFibreOpBound g
      (ccTensorBilinSymm g T) δ)
    (hUδ : gFibreOpBound g
      (ccTensorBilinSymm g U) δ)
    (hZδ : gFibreOpBound g
      (ccTensorBilinSymm g
        (0 : SmoothCcTensor g 0 2)) δ) :
    SmoothCcTensor g 4 2 :=
  pathIntegralCoeffField g 4 2
    (fun s =>
      secondOrderCoefficientPathKernel g T hTδ hZδ s -
        secondOrderCoefficientPathKernel g U hUδ hZδ s)
    (metricPerturbationPathDomain δ δ)
    metricPerturbationPathDomain_isOpen
    (by
      rw [Set.uIcc_of_le zero_le_one]
      exact Icc_subset_metricPerturbationPathDomain hδlt hδlt)
    (JointlySmoothCcTensorFamily.sub g
      (secondOrderCoefficientPathKernel_joint
        g T hδlt hTδ hZδ)
      (secondOrderCoefficientPathKernel_joint
        g U hδlt hUδ hZδ))

theorem lowerScaleActionCoefficients_secondOrderCoefficient_sub
    (g g_bg : SmoothRiemannianMetric I M)
    (T U : SmoothCcTensor g 0 2) {δ : ℝ}
    (hδlt : δ < 1)
    (hTδ : gFibreOpBound g
      (ccTensorBilinSymm g T) δ)
    (hUδ : gFibreOpBound g
      (ccTensorBilinSymm g U) δ)
    (hZδ : gFibreOpBound g
      (ccTensorBilinSymm g
        (0 : SmoothCcTensor g 0 2)) δ) :
    (lowerScaleActionCoefficients
        g g_bg T hδlt hTδ hZδ).secondOrderCoefficient -
        (lowerScaleActionCoefficients
          g g_bg U hδlt hUδ hZδ).secondOrderCoefficient =
      secondOrderCoefficientDifference
        g T U hδlt hTδ hUδ hZδ := by
  rw [RicciDeTurckLowOrder.secondOrderCoefficient_eq, RicciDeTurckLowOrder.secondOrderCoefficient_eq]
  have hSI : Set.uIcc (0 : ℝ) 1 ⊆
      metricPerturbationPathDomain δ δ := by
    rw [Set.uIcc_of_le zero_le_one]
    exact Icc_subset_metricPerturbationPathDomain hδlt hδlt
  rw [sub_sub_sub_cancel_right]
  have hT := pathIntegralCoeffField_add g
    (Φ := rhsDecompositionTop g T hTδ hZδ)
    (Ψ := RicciDeTurckLowOrder.ricciDeTurckSelfTopOrderCoefficient g T hTδ hZδ)
    metricPerturbationPathDomain_isOpen hSI
    (rhsDecompositionTop_joint g T hδlt hTδ hZδ)
    (RicciDeTurckLowOrder.selfTop_joint g T hTδ hZδ)
  have hU := pathIntegralCoeffField_add g
    (Φ := rhsDecompositionTop g U hUδ hZδ)
    (Ψ := RicciDeTurckLowOrder.ricciDeTurckSelfTopOrderCoefficient g U hUδ hZδ)
    metricPerturbationPathDomain_isOpen hSI
    (rhsDecompositionTop_joint g U hδlt hUδ hZδ)
    (RicciDeTurckLowOrder.selfTop_joint g U hUδ hZδ)
  refine (congrArg₂ (· - ·) hT hU).trans ?_
  exact pathIntegralCoeffField_sub g
    (Φ := secondOrderCoefficientPathKernel g T hTδ hZδ)
    (Ψ := secondOrderCoefficientPathKernel g U hUδ hZδ)
    metricPerturbationPathDomain_isOpen hSI
    (secondOrderCoefficientPathKernel_joint g T hδlt hTδ hZδ)
    (secondOrderCoefficientPathKernel_joint g U hδlt hUδ hZδ)

private theorem kernel_h2_lip
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 ≤ C ∧
      ∀ (T U : SmoothCcTensor g 0 2) {δ : ℝ},
        δ < 1 →
        (hTδ : gFibreOpBound g
          (ccTensorBilinSymm g T) δ) →
        (hUδ : gFibreOpBound g
          (ccTensorBilinSymm g U) δ) →
        (hZδ : gFibreOpBound g
          (ccTensorBilinSymm g
            (0 : SmoothCcTensor g 0 2)) δ) →
        ‖ccTensorToHs g 2 (2 : ℝ) T‖ ≤ ρ →
        ‖ccTensorToHs g 2 (2 : ℝ) U‖ ≤ ρ →
        ∀ {s : ℝ}, s ∈ Set.Icc (0 : ℝ) 1 →
          covariantJetNormSq g 2
              (secondOrderCoefficientPathKernel
                  g T hTδ hZδ s -
                secondOrderCoefficientPathKernel
                  g U hUδ hZδ s) ≤
            (C * ‖ccTensorToHs g 2 (2 : ℝ)
              (T - U)‖) ^ 2 := by
  obtain ⟨ρl, Cl, hρl, hCl, hlie⟩ := liePrincipal_pair_lip hDim g
  obtain ⟨ρp, Cp, hρp, hCp, hphi⟩ := metricPrincipalDefect_pair_lip hDim g
  obtain ⟨ρr, Cr, _, hρr, hCr, _, hr⟩ := ricciConnectionDifferenceTopOrderCoefficient_h2_bounds hDim g
  let ρ := min (min ρl ρp) ρr
  let C := Cl + Cp + 2 * Cr
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨ρ, C, lt_min (lt_min hρl hρp) hρr, hC, ?_⟩
  intro T U δ hδlt hTδ hUδ hZδ hT hU s hs
  let N : ℝ :=
    ‖ccTensorToHs g 2 (2 : ℝ) (T - U)‖
  let P : SmoothCcTensor g 0 2 := s • T
  let Q : SmoothCcTensor g 0 2 := s • U
  let gmT : SmoothRiemannianMetric I M :=
    metricPerturbationPath g T 0 hTδ hZδ s
  let gmU : SmoothRiemannianMetric I M :=
    metricPerturbationPath g U 0 hUδ hZδ s
  have hPtie := (MetricPathCoefficient.radial_metric g T hδlt hTδ hZδ hs).1
  have hQtie := (MetricPathCoefficient.radial_metric g U hδlt hUδ hZδ hs).1
  have hP := MetricPathCoefficient.radial_sobolev_le hs hT
  have hQ := MetricPathCoefficient.radial_sobolev_le hs hU
  have hPQ := MetricPathCoefficient.radial_sub_sobolev_le
    (T := T) (U := U) (σ := 2) hs (le_refl N)
  have hL := hlie P Q gmT gmU hPtie hQtie
    (hP.trans ((min_le_left _ _).trans (min_le_left _ _)))
    (hQ.trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hΦ := hphi P Q gmT gmU hPtie hQtie
    (hP.trans ((min_le_left _ _).trans (min_le_right _ _)))
    (hQ.trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hR := hr.sub_le P Q gmT gmU hPtie hQtie
    (hP.trans (min_le_right _ _)) (hQ.trans (min_le_right _ _))
  rw [secondOrderCoefficientPathKernel_pair_eq, lieDecomposition2_radial, lieDecomposition2_radial,
    ricciTop_radial, ricciTop_radial, ← smul_sub]
  have hsum := covariantJetNormSq_add_le_sq g (by positivity) (by positivity) hL hΦ
  have hsR := mul_le_mul_of_nonneg_left hR (sq_nonneg (-2 : ℝ))
  rw [← covariantJetNormSq_smul, ← mul_pow] at hsR
  rw [show (-2 : ℝ) * (Cr * ‖ccTensorToHs g 2 2 (P - Q)‖) =
    -(2 * (Cr * ‖ccTensorToHs g 2 2 (P - Q)‖)) by ring, neg_sq] at hsR
  refine (covariantJetNormSq_add_le_sq g (by positivity) (by positivity) hsum hsR).trans ?_
  refine (pow_le_pow_left₀ (by positivity) ?_ 2)
  exact le_trans (le_of_eq (show _ = C * ‖ccTensorToHs g 2 2 (P - Q)‖ by unfold C; ring))
    (mul_le_mul_of_nonneg_left hPQ hC)

private theorem secondOrderCoefficientDifference_h2_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 ≤ C ∧
      ∀ (T U : SmoothCcTensor g 0 2) {δ : ℝ},
        (hδlt : δ < 1) →
        (hTδ : gFibreOpBound g
          (ccTensorBilinSymm g T) δ) →
        (hUδ : gFibreOpBound g
          (ccTensorBilinSymm g U) δ) →
        (hZδ : gFibreOpBound g
          (ccTensorBilinSymm g
            (0 : SmoothCcTensor g 0 2)) δ) →
        ‖ccTensorToHs g 2 (2 : ℝ) T‖ ≤ ρ →
        ‖ccTensorToHs g 2 (2 : ℝ) U‖ ≤ ρ →
        covariantJetNormSq g 2
            (secondOrderCoefficientDifference
              g T U (δ := δ) hδlt hTδ hUδ hZδ) ≤
          (C * ‖ccTensorToHs g 2 (2 : ℝ)
            (T - U)‖) ^ 2 := by
  obtain ⟨ρ, C, hρ, hC, hkernel⟩ :=
    kernel_h2_lip hDim g
  refine ⟨ρ, C, hρ, hC, ?_⟩
  intro T U δ hδlt hTδ hUδ hZδ hT hU
  let Φ : ℝ → SmoothCcTensor g 4 2 := fun s =>
    secondOrderCoefficientPathKernel g T hTδ hZδ s -
      secondOrderCoefficientPathKernel g U hUδ hZδ s
  let S : Set ℝ := metricPerturbationPathDomain δ δ
  let N : ℝ :=
    ‖ccTensorToHs g 2 (2 : ℝ) (T - U)‖
  have hN : 0 ≤ N := norm_nonneg _
  have hCN : 0 ≤ C * N := mul_nonneg hC hN
  have hSI : Set.uIcc (0 : ℝ) 1 ⊆ S := by
    dsimp only [S]
    rw [Set.uIcc_of_le zero_le_one]
    exact Icc_subset_metricPerturbationPathDomain hδlt hδlt
  have hjoint :
      JointlySmoothCcTensorFamily g 4 2 (metricPerturbationPathDomain δ δ) Φ := by
    dsimp only [Φ]
    exact JointlySmoothCcTensorFamily.sub g
      (secondOrderCoefficientPathKernel_joint
        g T hδlt hTδ hZδ)
      (secondOrderCoefficientPathKernel_joint
        g U hδlt hUδ hZδ)
  have hpath := pathIntegralCoeffField_jetL2_le
    g 4 2 (Finset.range (2 + 1)) Φ S metricPerturbationPathDomain_isOpen hSI hjoint
    (B := (C * N) ^ 2)
    (fun s hs => by
      simpa only [Φ, covariantJetNormSq, N] using
        hkernel T U hδlt hTδ hUδ hZδ hT hU hs)
  simpa only [covariantJetNormSq, secondOrderCoefficientDifference, Φ, S, N, Nat.reduceAdd] using hpath

theorem secondOrderCoefficient_pairing_lipschitz_bound
    (hDim : Module.finrank ℝ E = 3)
    (g g_bg : SmoothRiemannianMetric I M) :
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 ≤ C ∧
      ∀ (T U : SmoothCcTensor g 0 2) {δ : ℝ},
        (hδlt : δ < 1) →
        (hTδ : gFibreOpBound g
          (ccTensorBilinSymm g T) δ) →
        (hUδ : gFibreOpBound g
          (ccTensorBilinSymm g U) δ) →
        (hZδ : gFibreOpBound g
          (ccTensorBilinSymm g
            (0 : SmoothCcTensor g 0 2)) δ) →
        ‖ccTensorToHs g 2 (2 : ℝ) T‖ ≤ ρ →
        ‖ccTensorToHs g 2 (2 : ℝ) U‖ ≤ ρ →
        let AT := lowerScaleActionCoefficients
          g g_bg T hδlt hTδ hZδ
        let AU := lowerScaleActionCoefficients
          g g_bg U hδlt hUδ hZδ
        (∀ x : M,
          riemannianFiberNormSq g 4 2 x
              ((AT.secondOrderCoefficient - AU.secondOrderCoefficient).toSection x) ≤
            (C * ‖ccTensorToHs g 2 (2 : ℝ)
              (T - U)‖) ^ 2) ∧
        covariantJetNormSq g 2 (AT.secondOrderCoefficient - AU.secondOrderCoefficient) ≤
          (C * ‖ccTensorToHs g 2 (2 : ℝ)
            (T - U)‖) ^ 2 := by
  obtain ⟨ρ, C0, hρ, hC0, hdiff⟩ :=
    secondOrderCoefficientDifference_h2_bound hDim g
  obtain ⟨Cpt, hCpt, hpoint⟩ :=
    exists_riemannianFiberNorm_le_iteratedCovGrad_l2_jetSum_supercritical g 4 2
  rw [show Module.finrank ℝ E / 2 + 2 = 3 by rw [hDim]] at hpoint
  let C : ℝ := (Cpt + 1) * C0
  have hC : 0 ≤ C :=
    mul_nonneg (add_nonneg hCpt (by norm_num)) hC0
  refine ⟨ρ, C, hρ, hC, ?_⟩
  intro T U δ hδlt hTδ hUδ hZδ hT hU
  dsimp only
  let D : SmoothCcTensor g 4 2 :=
    (lowerScaleActionCoefficients
        g g_bg T hδlt hTδ hZδ).secondOrderCoefficient -
      (lowerScaleActionCoefficients
        g g_bg U hδlt hUδ hZδ).secondOrderCoefficient
  let N : ℝ :=
    ‖ccTensorToHs g 2 (2 : ℝ) (T - U)‖
  have hN : 0 ≤ N := norm_nonneg _
  have hD_eq :
      D = secondOrderCoefficientDifference
        g T U hδlt hTδ hUδ hZδ := by
    exact lowerScaleActionCoefficients_secondOrderCoefficient_sub
      g g_bg T U hδlt hTδ hUδ hZδ
  have hDjet0 :
      covariantJetNormSq g 2 D ≤ (C0 * N) ^ 2 := by
    rw [hD_eq]
    simpa only [N] using
      hdiff T U hδlt hTδ hUδ hZδ hT hU
  have hC0C : C0 ≤ C := by
    dsimp only [C]
    calc
      C0 = 1 * C0 := by ring
      _ ≤ (Cpt + 1) * C0 :=
        mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_left hCpt) hC0
  have hptC : Cpt * C0 ≤ C := by
    dsimp only [C]
    ring_nf
    exact le_add_of_nonneg_right hC0
  have hjet :
      covariantJetNormSq g 2 D ≤ (C * N) ^ 2 :=
    hDjet0.trans
      (pow_le_pow_left₀ (mul_nonneg hC0 hN)
        (mul_le_mul_of_nonneg_right hC0C hN) 2)
  refine ⟨?_, ?_⟩
  · intro x
    calc
      riemannianFiberNormSq g 4 2 x
          (D.toSection x) ≤
        Cpt ^ 2 * covariantJetNormSq g 2 D :=
          hpoint D x
      _ ≤ Cpt ^ 2 * (C0 * N) ^ 2 :=
        mul_le_mul_of_nonneg_left
          hDjet0
          (sq_nonneg Cpt)
      _ = (Cpt * C0 * N) ^ 2 := by ring
      _ ≤ (C * N) ^ 2 :=
        pow_le_pow_left₀
          (mul_nonneg (mul_nonneg hCpt hC0) hN)
          (mul_le_mul_of_nonneg_right hptC hN) 2
  · simpa only [D, N] using hjet

theorem secondOrderAction_pairing_lipschitz_bound
    (hDim : Module.finrank ℝ E = 3)
    (g g_bg : SmoothRiemannianMetric I M) :
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 ≤ C ∧
      ∀ (T U : SmoothCcTensor g 0 2) {δ : ℝ},
        (hδlt : δ < 1) →
        (hTδ : gFibreOpBound g
          (ccTensorBilinSymm g T) δ) →
        (hUδ : gFibreOpBound g
          (ccTensorBilinSymm g U) δ) →
        (hZδ : gFibreOpBound g
          (ccTensorBilinSymm g
            (0 : SmoothCcTensor g 0 2)) δ) →
        ‖ccTensorToHs g 2 (2 : ℝ) T‖ ≤ ρ →
        ‖ccTensorToHs g 2 (2 : ℝ) U‖ ≤ ρ →
        let AT := lowerScaleActionCoefficients
          g g_bg T hδlt hTδ hZδ
        let AU := lowerScaleActionCoefficients
          g g_bg U hδlt hUδ hZδ
        ‖AT.secondOrderActionFourthToSecondOrder -
            AU.secondOrderActionFourthToSecondOrder‖ ≤
          C * ‖ccTensorToHs g 2 (2 : ℝ)
            (T - U)‖ ∧
        ‖AT.secondOrderActionThirdToFirstOrder -
            AU.secondOrderActionThirdToFirstOrder‖ ≤
          C * ‖ccTensorToHs g 2 (2 : ℝ)
            (T - U)‖ := by
  obtain ⟨ρ, C2, hρ, hC2, hc2⟩ :=
    secondOrderCoefficient_pairing_lipschitz_bound hDim g g_bg
  obtain ⟨Ca, hCa, ha2⟩ :=
    secondOrderAction_sobolev_extension_difference_bound hDim g
  let C : ℝ := Ca * C2
  have hC : 0 ≤ C := mul_nonneg hCa hC2
  refine ⟨ρ, C, hρ, hC, ?_⟩
  intro T U δ hδlt hTδ hUδ hZδ hT hU
  dsimp only
  let AT : LowerScaleActionCoefficients g :=
    lowerScaleActionCoefficients
      g g_bg T hδlt hTδ hZδ
  let AU : LowerScaleActionCoefficients g :=
    lowerScaleActionCoefficients
      g g_bg U hδlt hUδ hZδ
  let N : ℝ :=
    ‖ccTensorToHs g 2 (2 : ℝ) (T - U)‖
  have hN : 0 ≤ N := norm_nonneg _
  obtain ⟨_, hjet⟩ :=
    hc2 T U hδlt hTδ hUδ hZδ hT hU
  have hR : 0 ≤ C2 * N := mul_nonneg hC2 hN
  obtain ⟨hHi, hLo⟩ :=
    ha2 AT AU (C2 * N) hR
      (by simpa only [AT, AU, N] using hjet)
  refine ⟨hHi.trans_eq ?_, hLo.trans_eq ?_⟩
  · dsimp only [C]
    ring
  · dsimp only [C]
    ring

end DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

end
