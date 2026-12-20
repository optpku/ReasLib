/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.MetricPrincipalDefect.Deviation
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.MetricPrincipalDefect.Symmetry
import ReasLib.Geometry.DifferentialGeometry.Analysis.Estimates.ProductBounds
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.TensorHilbert.CovariantJet.Naturality
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Permutation.FiberNorm
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.RHS.Decomposition.AtZero
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.RHS.PathIntegral
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Application.SecondOrderSobolevBound
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.Estimates.OperatorField.H1H2Application
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Parametric.JetIntegral
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.PrincipalCometric.CoefficientBounds
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.MetricPrincipalDefect.CurvatureContraction
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.TensorHilbert.RicciDeTurck.Remainder.Coefficient.L2JetMoser

open DifferentialGeometry.TensorMetric (
  riemannianFiberNormSq riemannianFiberNormSq_add_le riemannianFiberNormSq_nonneg
  riemannianFiberNormSq_sub_le)

open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold Set Filter Topology DifferentialGeometry.Tensor0SBundle ContinuousLinearMap
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry.Analysis.Spectral

open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Analysis.Sobolev
    DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.PDE.DeTurck.RicciLinearization

open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Connection
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Spectral.DeTurckCoefficients
open DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

variable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance instCompleteSpaceE : CompleteSpace E :=
  FiniteDimensional.complete ℝ E

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem phi_dev_joint
    (g₀ : SmoothRiemannianMetric I M)
    (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ : metricCauchySchwarzBound g₀
      (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ' : metricCauchySchwarzBound g₀
      (ccTensorBilinSymm (I := I) g₀ T') δ') :
    JointlySmoothCcTensorFamily g₀ 4 2 (metricPerturbationPathDomain δ δ')
      (fun s => deTurckMetricPrincipalDefectTotal (I := I) (M := M) g₀
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) -
        deTurckMetricPrincipalDefectTotal (I := I) (M := M) g₀ g₀) := by
  exact JointlySmoothCcTensorFamily.sub g₀ (rhs_top_path_joint g₀ T T' hδ hδ')
    (JointlySmoothCcTensorFamily.const g₀ (deTurckMetricPrincipalDefectTotal g₀ g₀))

omit [BoundarylessManifold I M] in
omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem lieDecomposition2_cap
    (g : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2)
    {δ : ℝ} (hδ_lt : δ < 1) (hδ0 : 0 ≤ δ)
    (hδ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) δ)
    (hδZ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g
        (0 : SmoothCcTensor g 0 2)) δ)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g 4 2 x
        ((lieDecomposition2 (I := I) (M := M) g T hδ hδZ s).toSection x) ≤
      (4 * deTurckTermFibreConst (Module.finrank ℝ E) *
        (δ / (1 - δ) ^ 2)) ^ 2 := by
  let gm := metricPerturbationPath (I := I) g T 0 hδ hδZ s
  let P := convexPerturbation (I := I) g T 0 s
  have hsmem : s ∈ metricPerturbationPathDomain δ δ :=
    Icc_subset_metricPerturbationPathDomain hδ_lt hδ_lt hs
  have htie : ∀ (y : M) (v w : TangentSpace I y),
      gm.inner y v w =
        g.inner y v w + ccTensorBilinSymm (I := I) g P y v w :=
    fun y v w => metricPerturbationPath_inner_of_mem
      (I := I) g T 0 hδ hδZ hsmem y v w
  have hP : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g P) δ := by
    intro y v w
    have hraw := convexPerturbation_gFibreOpBound_abs
      (I := I) g T 0 hδ hδZ s y v w
    have heq : |1 - s| * δ + |s| * δ = δ := by
      rw [abs_of_nonneg (by linarith [hs.2] : (0 : ℝ) ≤ 1 - s),
        abs_of_nonneg hs.1]
      ring
    rwa [heq] at hraw
  let B := deTurckTermFibreConst (Module.finrank ℝ E) *
    (δ / (1 - δ) ^ 2)
  have hmono : ∀ σ : Equiv.Perm (Fin 4),
      riemannianFiberNormSq (I := I) (M := M) g 4 2 x
          ((curvatureDecompositionMonomialCoeffField (I := I) (M := M) g gm
            (ccTensorUnitValueSection (I := I) (M := M) g
              (ccTensor02Symm (I := I) (M := M) g T))
            (ccTensorUnitValueSection_contMDiff (I := I) (M := M) g
              (ccTensor02Symm (I := I) (M := M) g T)) σ).toSection x) ≤ B ^ 2 := by
    intro σ
    have hunit : ∀ (y : M) (v w : TangentSpace I y),
        |Tensor0SSpace.toModel
          (ccTensorUnitValueSection (I := I) (M := M) g
            (ccTensor02Symm (I := I) (M := M) g T) y) ![(v : E), (w : E)]| ≤
          δ * Real.sqrt (g.inner y v v) * Real.sqrt (g.inner y w w) := by
      intro y v w
      change |unitModel (I := I) (M := M) g 2
        (ccTensor02Symm (I := I) (M := M) g T) y ![v, w]| ≤ _
      rw [unitModel_eq_ccTensorBilin, smoothCcTensorBilinForm_ccTensor02Symm]
      exact hδ y v w
    rw [curvatureDecompositionMonomialCoeffField_toSection]
    simpa only [B] using
      (riemannianFiberNormSq_curvatureDecompositionMonomialBiContrFib_le
        (I := I) (M := M) g gm P htie hδ_lt hP
        (ccTensorUnitValueSection (I := I) (M := M) g
          (ccTensor02Symm (I := I) (M := M) g T))
        hδ0 hunit σ x)
  have heps : ∀ i : Fin 3, |lieDecompositionEps i| ≤ (1 : ℝ) := by
    intro i
    fin_cases i <;> simp [lieDecompositionEps]
  let U : Fin 3 → TensorRSSpace 4 2 I x := fun i =>
    ((lieDecompositionEps i) •
      curvatureDecompositionMonomialCoeffField (I := I) (M := M) g gm
        (ccTensorUnitValueSection (I := I) (M := M) g
          (ccTensor02Symm (I := I) (M := M) g T))
        (ccTensorUnitValueSection_contMDiff (I := I) (M := M) g
          (ccTensor02Symm (I := I) (M := M) g T))
        (lieDecompositionQ i)).toSection x
  have hterm : ∀ i : Fin 3,
      riemannianFiberNormSq (I := I) (M := M) g 4 2 x
          (U i) ≤ B ^ 2 := by
    intro i
    simp only [U]
    rw [SmoothCcTensor.toSection_smul, ContMDiffSection.coe_smul, Pi.smul_apply,
      DifferentialGeometry.TensorMetric.riemannianFiberNormSq_smul]
    have he2 : (lieDecompositionEps i) ^ 2 ≤ 1 := by
      nlinarith [abs_nonneg (lieDecompositionEps i), sq_abs (lieDecompositionEps i), heps i]
    exact (mul_le_mul he2 (hmono (lieDecompositionQ i))
      (riemannianFiberNormSq_nonneg (I := I) (M := M) g 4 2 x _) (by norm_num)).trans
      (by nlinarith [sq_nonneg B])
  rw [lieDecomposition2, deTurckLieCovariantDerivativeDecompositionC2Family_eq_ccTensor02Symm_weight,
    SmoothCcTensor.toSection_smul, ContMDiffSection.coe_smul, Pi.smul_apply,
    DifferentialGeometry.TensorMetric.riemannianFiberNormSq_smul]
  simp only [Fin.sum_univ_three, SmoothCcTensor.toSection_add,
    ContMDiffSection.coe_add, Pi.add_apply]
  change s ^ 2 * riemannianFiberNormSq (I := I) (M := M) g 4 2 x
    (U 0 + U 1 + U 2) ≤ _
  have hadd01 := riemannianFiberNormSq_add_le
    (I := I) (M := M) g 4 2 x (U 0) (U 1)
  have hadd := riemannianFiberNormSq_add_le
    (I := I) (M := M) g 4 2 x (U 0 + U 1) (U 2)
  have hsum : riemannianFiberNormSq (I := I) (M := M) g 4 2 x
      (U 0 + U 1 + U 2) ≤ 10 * B ^ 2 := by
    nlinarith [hterm 0, hterm 1, hterm 2, hadd01, hadd]
  have hsum0 := riemannianFiberNormSq_nonneg
    (I := I) (M := M) g 4 2 x (U 0 + U 1 + U 2)
  have hs2 : s ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2]
  have hscaled : s ^ 2 * riemannianFiberNormSq
      (I := I) (M := M) g 4 2 x (U 0 + U 1 + U 2) ≤ 10 * B ^ 2 := by
    exact (mul_le_mul_of_nonneg_right hs2 hsum0).trans (by simpa using hsum)
  have htarget : (4 * deTurckTermFibreConst (Module.finrank ℝ E) *
      (δ / (1 - δ) ^ 2)) ^ 2 = 16 * B ^ 2 := by
    simp only [B]
    ring
  rw [htarget]
  nlinarith [hscaled, sq_nonneg B]

omit [SigmaCompactSpace M] in
theorem metricPrincipalDefect_cap
    (g : SmoothRiemannianMetric I M) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (gm : SmoothRiemannianMetric I M) (P : SmoothCcTensor g 0 2)
        {δ : ℝ}, δ < 1 → 0 ≤ δ →
        (∀ (y : M) (v w : TangentSpace I y),
          gm.inner y v w =
            g.inner y v w + ccTensorBilinSymm (I := I) g P y v w) →
        gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g P) δ →
        ∀ x : M,
        riemannianFiberNormSq (I := I) (M := M) g 4 2 x
            ((deTurckMetricPrincipalDefectTotal (I := I) (M := M) g gm -
              deTurckMetricPrincipalDefectTotal (I := I) (M := M) g g).toSection x) ≤
          (K * (δ / (1 - δ))) ^ 2 := by
  let K0 := principalDefectJetC (E := E)
  let n : ℝ := Module.finrank ℝ E
  let K := Real.sqrt K0 * n
  have hK0 := principalDefectJetC_nonneg (E := E)
  refine ⟨K, mul_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _), ?_⟩
  intro gm P δ hδ_lt hδ htie hP x
  let S : ℝ := riemannianFiberNormSq (I := I) (M := M) g 2 2 x
    ((inverseMetricDifferenceSlotCoefficient (I := I) g gm).toSection x)
  have hS : S ≤ (n * (δ / (1 - δ))) ^ 2 := by
    dsimp only [S, n]
    change riemannianFiberNormSq (I := I) (M := M) g 2 2 x
      (show TensorRSSpace 2 2 I x from
        TensorRSSpace.ofCLM
          (DifferentialGeometry.Analysis.Sobolev.TensorHilbert.metricComparisonDifferenceSlotEndo
            (I := I) g gm x)) ≤ _
    exact
      DifferentialGeometry.Analysis.Sobolev.TensorHilbert.riemannianFiberNormSq_gInvDiffSlotEndo_le
        (I := I) (M := M) g gm (ccTensorBilinSymm (I := I) g P)
          htie hδ_lt hδ hP x
  have hscaled := (principalDefect_riemannianFiberNormSq_le g gm 0 x).trans
    (mul_le_mul_of_nonneg_left hS hK0)
  dsimp only [K, K0]
  rw [mul_assoc, mul_pow, Real.sq_sqrt hK0]
  exact hscaled

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
theorem path_add_sub_cap
    (g : SmoothRiemannianMetric I M) (r : ℕ)
    {δ δ' : ℝ}
    (hSI : Set.uIcc (0 : ℝ) 1 ⊆ metricPerturbationPathDomain δ δ')
    (Φ Ψ : ℝ → SmoothCcTensor g r 2) (C : SmoothCcTensor g r 2)
    (hΦ : JointlySmoothCcTensorFamily g r 2 (metricPerturbationPathDomain δ δ') Φ)
    (hΨ : JointlySmoothCcTensorFamily g r 2 (metricPerturbationPathDomain δ δ') Ψ)
    (hK : JointlySmoothCcTensorFamily g r 2 (metricPerturbationPathDomain δ δ') (fun t => Φ t + Ψ t - C))
    (x : M) (Λ : ℝ) (hΛ : 0 ≤ Λ)
    (hcap : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      riemannianFiberNormSq (I := I) (M := M) g r 2 x
          ((Φ t + Ψ t - C).toSection x) ≤ Λ ^ 2) :
    riemannianFiberNormSq (I := I) (M := M) g r 2 x
        ((pathIntegralCoeffField (I := I) (M := M) g r 2 Φ
              (metricPerturbationPathDomain δ δ') metricPerturbationPathDomain_isOpen hSI hΦ +
            pathIntegralCoeffField (I := I) (M := M) g r 2 Ψ
              (metricPerturbationPathDomain δ δ') metricPerturbationPathDomain_isOpen hSI hΨ -
            C).toSection x) ≤ Λ ^ 2 := by
  let K : ℝ → SmoothCcTensor g r 2 := fun t => Φ t + Ψ t - C
  rw [pathIntegralCoeffField_add_sub]
  apply riemannianFiberNormSq_pathIntegralCoeffField_le_sq
    (I := I) (M := M) g r 2 K
      (metricPerturbationPathDomain δ δ') metricPerturbationPathDomain_isOpen hSI hK
      x Λ
  intro t ht
  have hsqrt := Real.sqrt_le_sqrt (hcap t ht)
  simpa only [K, Real.sqrt_sq hΛ] using hsqrt

/-- Transfer the inverse-metric estimate along a segment. The pointwise
bound uses only the H² radius, while the derivative sum uses the chosen Hⁿ
radius. No higher-order radius enters the smallness assumption. -/
theorem principalDefect_path_bounds
    (g : SmoothRiemannianMetric I M) (n : ℕ) {ρ C : ℝ} (hC : 0 ≤ C)
    (hinv : ∀ (P : SmoothCcTensor g 0 2) (g₁ : SmoothRiemannianMetric I M),
      ‖ccTensorToHs g 2 2 P‖ ≤ ρ →
      (∀ (y : M) (v w : TangentSpace I y),
        g₁.inner y v w = g.inner y v w + ccTensorBilinSymm g P y v w) →
      (∀ x : M, riemannianFiberNormSq g 2 2 x
        ((inverseMetricDifferenceSlotCoefficient g g₁).toSection x) ≤
        (C * ‖ccTensorToHs g 2 2 P‖) ^ 2) ∧
      covariantJetNormSq g n (inverseMetricDifferenceSlotCoefficient g g₁) ≤
        (C * ‖ccTensorToHs g 2 (n : ℝ) P‖) ^ 2)
    (T T' : SmoothCcTensor g 0 2)
    {δ : ℝ} (hδ_lt : δ < 1) (hδ : metricCauchySchwarzBound g (ccTensorBilinSymm g T) δ)
    {δ' : ℝ} (hδ'_lt : δ' < 1) (hδ' : metricCauchySchwarzBound g (ccTensorBilinSymm g T') δ')
    {R Z : ℝ} (hR : R ≤ ρ)
    (hT : ‖ccTensorToHs g 2 2 T‖ ≤ R) (hT' : ‖ccTensorToHs g 2 2 T'‖ ≤ R)
    (hZ : ‖ccTensorToHs g 2 (n : ℝ) T‖ ≤ Z) (hZ' : ‖ccTensorToHs g 2 (n : ℝ) T'‖ ≤ Z)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    let g₁ := metricPerturbationPath g T T' hδ hδ' s
    let D := deTurckMetricPrincipalDefectTotal g g₁ - deTurckMetricPrincipalDefectTotal g g
    let K := Real.sqrt (principalDefectJetC (E := E)) * C
    (∀ x : M, riemannianFiberNormSq g 4 2 x (D.toSection x) ≤ (K * R) ^ 2) ∧
      covariantJetNormSq g n D ≤ (K * Z) ^ 2 := by
  let P := convexPerturbation g T T' s
  let g₁ := metricPerturbationPath g T T' hδ hδ' s
  have hP : ‖ccTensorToHs g 2 2 P‖ ≤ R :=
    norm_map_convexPerturbation_le g (ccToHsLin g 2 2) T T' hs hT hT'
  have hPn : ‖ccTensorToHs g 2 (n : ℝ) P‖ ≤ Z :=
    norm_map_convexPerturbation_le g (ccToHsLin g 2 n) T T' hs hZ hZ'
  obtain ⟨hp, hj⟩ := hinv P g₁ (hP.trans hR)
    (metricPerturbationPath_inner_of_mem g T T' hδ hδ'
      (Icc_subset_metricPerturbationPathDomain hδ_lt hδ'_lt hs))
  have hK := principalDefectJetC_nonneg (E := E)
  have hscale {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
      principalDefectJetC (E := E) * (C * a) ^ 2 ≤
        (Real.sqrt (principalDefectJetC (E := E)) * C * b) ^ 2 := by
    rw [mul_assoc, mul_pow (Real.sqrt _), Real.sq_sqrt hK]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hC ha)
      (mul_le_mul_of_nonneg_left hab hC) 2) hK
  exact ⟨fun x => (principalDefect_riemannianFiberNormSq_le g g₁ 0 x).trans
      ((mul_le_mul_of_nonneg_left (hp x) hK).trans (hscale (norm_nonneg _) hP)),
    (covariantJetNormSq_deTurckMetricPrincipalDefectTotal_sub_le g g₁ n).trans
      ((mul_le_mul_of_nonneg_left hj hK).trans (hscale (norm_nonneg _) hPn))⟩

theorem phi_dev_h2
    (hDim : Module.finrank ℝ E = 3)
    (g₀ : SmoothRiemannianMetric I M) :
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 ≤ C ∧
      ∀ (T T' : SmoothCcTensor g₀ 0 2)
        {δ : ℝ} (_hδ_lt : δ < 1)
        (hδ : metricCauchySchwarzBound g₀
          (ccTensorBilinSymm (I := I) g₀ T) δ)
        {δ' : ℝ} (_hδ'_lt : δ' < 1)
        (hδ' : metricCauchySchwarzBound g₀
          (ccTensorBilinSymm (I := I) g₀ T') δ')
        {R : ℝ}, 0 ≤ R → R ≤ ρ →
        ‖ccTensorToHs (I := I) (M := M) g₀ 2 (2 : ℝ) T‖ ≤ R →
        ‖ccTensorToHs (I := I) (M := M) g₀ 2 (2 : ℝ) T'‖ ≤ R →
        ∀ {s : ℝ}, 0 ≤ s → s ≤ 1 →
          (∀ x : M,
            riemannianFiberNormSq (I := I) (M := M) g₀ 4 2 x
                ((deTurckMetricPrincipalDefectTotal (I := I) (M := M) g₀
                    (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) -
                  deTurckMetricPrincipalDefectTotal (I := I) (M := M) g₀ g₀).toSection x) ≤
              (C * R) ^ 2) ∧
            (∑ i ∈ Finset.range 3,
              ‖iteratedCovGrad (I := I) g₀ 4 2 i
                (deTurckMetricPrincipalDefectTotal (I := I) (M := M) g₀
                    (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) -
                  deTurckMetricPrincipalDefectTotal (I := I) (M := M) g₀ g₀)‖ ^ 2) ≤
              (C * R) ^ 2 := by
  obtain ⟨ρ, C, hρ, hC, hinv⟩ :=
    exists_inverseMetricDifferenceSlotCoefficient_secondOrder_bound hDim g₀
  refine ⟨ρ, Real.sqrt (principalDefectJetC (E := E)) * C, hρ,
    mul_nonneg (Real.sqrt_nonneg _) hC, ?_⟩
  intro T T' δ hδ_lt hδ δ' hδ'_lt hδ' R _ hRρ hT hT' s hs0 hs1
  refine principalDefect_path_bounds g₀ 2 (ρ := ρ) hC ?_ T T' hδ_lt hδ hδ'_lt hδ'
    hRρ hT hT' ?_ ?_ ⟨hs0, hs1⟩
  · simpa only [Nat.cast_ofNat, covariantJetNormSq, Nat.reduceAdd] using hinv
  · simpa only [Nat.cast_ofNat] using hT
  · simpa only [Nat.cast_ofNat] using hT'

omit [NeZero (Module.finrank ℝ E)] in
/-- Averaging preserves a pointwise cap and the finite derivative sum,
with independent bounds for the two estimates. -/
theorem top_path_dev_of_bound
    (g₀ : SmoothRiemannianMetric I M) (n : ℕ) (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ_lt : δ < 1) (hδ : metricCauchySchwarzBound g₀ (ccTensorBilinSymm g₀ T) δ)
    {δ' : ℝ} (hδ'_lt : δ' < 1) (hδ' : metricCauchySchwarzBound g₀ (ccTensorBilinSymm g₀ T') δ')
    {B A : ℝ} (hB : 0 ≤ B)
    (hdev : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      let D := deTurckMetricPrincipalDefectTotal g₀ (metricPerturbationPath g₀ T T' hδ hδ' s) -
        deTurckMetricPrincipalDefectTotal g₀ g₀
      (∀ x : M, riemannianFiberNormSq g₀ 4 2 x (D.toSection x) ≤ B ^ 2) ∧
        covariantJetNormSq g₀ n D ≤ A) :
    let D := rhsTopPathIntegral g₀ T T' hδ_lt hδ hδ'_lt hδ' -
      deTurckMetricPrincipalDefectTotal g₀ g₀
    (∀ x : M, riemannianFiberNormSq g₀ 4 2 x (D.toSection x) ≤ B ^ 2) ∧
      covariantJetNormSq g₀ n D ≤ A := by
  have hSI : Set.uIcc (0 : ℝ) 1 ⊆ metricPerturbationPathDomain δ δ' := by
    rw [Set.uIcc_of_le zero_le_one]
    exact Icc_subset_metricPerturbationPathDomain hδ_lt hδ'_lt
  have hSopen : IsOpen (metricPerturbationPathDomain δ δ') :=
    metricPerturbationPathDomain_isOpen
  let Φ : ℝ → SmoothCcTensor g₀ 4 2 := fun s =>
    deTurckMetricPrincipalDefectTotal (I := I) (M := M) g₀
        (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) -
      deTurckMetricPrincipalDefectTotal (I := I) (M := M) g₀ g₀
  have hjpath := rhs_top_path_joint (I := I) (M := M) g₀ T T' hδ hδ'
  have hjdev : JointlySmoothCcTensorFamily g₀ 4 2 (metricPerturbationPathDomain δ δ') Φ := by
    simpa [Φ] using phi_dev_joint (I := I) (M := M) g₀ T T' hδ hδ'
  let Pdev : SmoothCcTensor g₀ 4 2 :=
    pathIntegralCoeffField (I := I) (M := M) g₀ 4 2 Φ
      (metricPerturbationPathDomain δ δ') hSopen hSI hjdev
  have heq : rhsTopPathIntegral (I := I) (M := M) g₀ T T'
      hδ_lt hδ hδ'_lt hδ' -
      deTurckMetricPrincipalDefectTotal (I := I) (M := M) g₀ g₀ = Pdev := by
    have h := pathIntegralCoeffField_sub g₀
      (Φ := fun s => deTurckMetricPrincipalDefectTotal g₀
        (metricPerturbationPath g₀ T T' hδ hδ' s))
      (Ψ := fun _ => deTurckMetricPrincipalDefectTotal g₀ g₀)
      hSopen hSI hjpath (JointlySmoothCcTensorFamily.const g₀ _)
    rw [pathIntegralCoeffField_const] at h
    exact h
  dsimp only
  rw [heq]
  refine ⟨fun x => ?_, pathIntegralCoeffField_jetL2_le g₀ 4 2 (Finset.range (n + 1))
    Φ _ hSopen hSI hjdev (fun t ht => (hdev t ht).2)⟩
  apply riemannianFiberNormSq_pathIntegralCoeffField_le_sq g₀ 4 2 Φ _ hSopen hSI hjdev x B
  intro t ht
  exact (Real.sqrt_le_sqrt ((hdev t ht).1 x)).trans_eq (Real.sqrt_sq hB)

theorem top_path_dev_h2
    (hDim : Module.finrank ℝ E = 3)
    (g₀ : SmoothRiemannianMetric I M) :
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 ≤ C ∧
      ∀ (T T' : SmoothCcTensor g₀ 0 2)
        {δ : ℝ} (hδ_lt : δ < 1)
        (hδ : metricCauchySchwarzBound g₀
          (ccTensorBilinSymm (I := I) g₀ T) δ)
        {δ' : ℝ} (hδ'_lt : δ' < 1)
        (hδ' : metricCauchySchwarzBound g₀
          (ccTensorBilinSymm (I := I) g₀ T') δ')
        {R : ℝ}, 0 ≤ R → R ≤ ρ →
        ‖ccTensorToHs (I := I) (M := M) g₀ 2 (2 : ℝ) T‖ ≤ R →
        ‖ccTensorToHs (I := I) (M := M) g₀ 2 (2 : ℝ) T'‖ ≤ R →
          (∀ x : M,
            riemannianFiberNormSq (I := I) (M := M) g₀ 4 2 x
                ((rhsTopPathIntegral (I := I) (M := M) g₀ T T'
                    hδ_lt hδ hδ'_lt hδ' -
                  deTurckMetricPrincipalDefectTotal (I := I) (M := M) g₀ g₀).toSection x) ≤
              (C * R) ^ 2) ∧
            (∑ i ∈ Finset.range 3,
              ‖iteratedCovGrad (I := I) g₀ 4 2 i
                (rhsTopPathIntegral (I := I) (M := M) g₀ T T'
                    hδ_lt hδ hδ'_lt hδ' -
                  deTurckMetricPrincipalDefectTotal (I := I) (M := M) g₀ g₀)‖ ^ 2) ≤
              (C * R) ^ 2 := by
  classical
  obtain ⟨ρ, C, hρ, hC, hdev⟩ := phi_dev_h2 (I := I) (M := M) hDim g₀
  refine ⟨ρ, C, hρ, hC, ?_⟩
  intro T T' δ hδ_lt hδ δ' hδ'_lt hδ' R hR hRρ hT hT'
  exact top_path_dev_of_bound g₀ 2 T T' hδ_lt hδ hδ'_lt hδ' (mul_nonneg hC hR)
    (fun _ hs => hdev T T' hδ_lt hδ hδ'_lt hδ' hR hRρ hT hT' hs.1 hs.2)

omit [SigmaCompactSpace M] in
theorem top_path_split
    (g₀ : SmoothRiemannianMetric I M)
    (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : metricCauchySchwarzBound g₀
      (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ'_lt : δ' < 1)
    (hδ' : metricCauchySchwarzBound g₀
      (ccTensorBilinSymm (I := I) g₀ T') δ')
    (U : SmoothCcTensor g₀ 0 2) :
    operatorFieldApply (I := I) (M := M) g₀ 4 2
        (rhsTopPathIntegral (I := I) (M := M) g₀ T T'
          hδ_lt hδ hδ'_lt hδ')
        (iteratedCovGrad (I := I) g₀ 0 2 2 U) -
      rawTensorConnLapSmooth (I := I) g₀ 0 2 U =
    operatorFieldApply (I := I) (M := M) g₀ 4 2
        (rhsTopPathIntegral (I := I) (M := M) g₀ T T'
            hδ_lt hδ hδ'_lt hδ' -
          deTurckMetricPrincipalDefectTotal (I := I) (M := M) g₀ g₀)
        (iteratedCovGrad (I := I) g₀ 0 2 2 U) +
      operatorFieldApply (I := I) (M := M) g₀ 2 2
        (metricPrincipalDefectCurvCoeff (I := I) g₀ g₀)
        (iteratedCovGrad (I := I) g₀ 0 2 0 U) := by
  have hlap : rawTensorConnLapSmooth (I := I) g₀ 0 2 U =
      operatorFieldApply (I := I) (M := M) g₀ 4 2
        (pureTrace g₀ g₀ 2)
        (iteratedCovGrad (I := I) g₀ 0 2 2 U) := by
    apply smoothCcTensor_ext_of_unitModel
    intro x
    apply ContinuousMultilinearMap.ext
    intro v
    exact rawTensorConnLapSmooth_eq_operatorFieldApplication_cometricDoubleTrace
      (I := I) (M := M) g₀ U x v
  rw [hlap, ← operatorFieldApplication_sub_left]
  rw [show rhsTopPathIntegral (I := I) (M := M) g₀ T T'
          hδ_lt hδ hδ'_lt hδ' -
        pureTrace g₀ g₀ 2 =
      (rhsTopPathIntegral (I := I) (M := M) g₀ T T'
          hδ_lt hδ hδ'_lt hδ' -
        deTurckMetricPrincipalDefectTotal (I := I) (M := M) g₀ g₀) +
      (deTurckMetricPrincipalDefectTotal (I := I) (M := M) g₀ g₀ -
        pureTrace g₀ g₀ 2) by abel]
  rw [operatorFieldApplication_add_left, operatorFieldApplication_sub_left,
    metricPrincipalDefect_curvature_contraction (I := I) (M := M) g₀ g₀ U]

theorem fixed_curv_h1
    (hDim : Module.finrank ℝ E = 3)
    (g₀ : SmoothRiemannianMetric I M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ U : SmoothCcTensor g₀ 0 2,
      ‖ccTensorToHs (I := I) (M := M) g₀ 2 (1 : ℝ)
          (operatorFieldApply (I := I) (M := M) g₀ 2 2
            (metricPrincipalDefectCurvCoeff (I := I) g₀ g₀) U)‖ ≤
        C * ‖ccTensorToHs (I := I) (M := M) g₀ 2 (2 : ℝ) U‖ := by
  obtain ⟨C, hC, h⟩ := operator_field_application_h1_h2_to_h1_bound hDim g₀ 2 2
  let Φ := metricPrincipalDefectCurvCoeff g₀ g₀
  let B := Real.sqrt (covariantJetNormSq g₀ 1 Φ)
  refine ⟨C * B, mul_nonneg hC (Real.sqrt_nonneg _), fun U => h Φ U B (Real.sqrt_nonneg _) ?_⟩
  exact (Real.sq_sqrt (covariantJetNormSq_nonneg g₀ Φ)).symm.le

theorem top_path_h1
    (hDim : Module.finrank ℝ E = 3)
    (g₀ : SmoothRiemannianMetric I M) :
    ∃ Ctop Clow : ℝ, 0 ≤ Ctop ∧ 0 ≤ Clow ∧
      ∀ (T T' : SmoothCcTensor g₀ 0 2)
        {δ : ℝ} (hδ_lt : δ < 1)
        (hδ : metricCauchySchwarzBound g₀
          (ccTensorBilinSymm (I := I) g₀ T) δ)
        {δ' : ℝ} (hδ'_lt : δ' < 1)
        (hδ' : metricCauchySchwarzBound g₀
          (ccTensorBilinSymm (I := I) g₀ T') δ')
        (U : SmoothCcTensor g₀ 0 2) (A : ℝ),
        0 ≤ A →
        (∑ j ∈ Finset.range 3,
          ‖iteratedCovGrad (I := I) g₀ 4 2 j
            (rhsTopPathIntegral (I := I) (M := M) g₀ T T'
                hδ_lt hδ hδ'_lt hδ' -
              deTurckMetricPrincipalDefectTotal (I := I) (M := M) g₀ g₀)‖ ^ 2) ≤ A ^ 2 →
        ‖ccTensorToHs (I := I) (M := M) g₀ 2 (1 : ℝ)
          (operatorFieldApply (I := I) (M := M) g₀ 4 2
              (rhsTopPathIntegral (I := I) (M := M) g₀ T T'
                hδ_lt hδ hδ'_lt hδ')
              (iteratedCovGrad (I := I) g₀ 0 2 2 U) -
            rawTensorConnLapSmooth (I := I) g₀ 0 2 U)‖ ≤
          Ctop * A * ‖ccTensorToHs (I := I) (M := M) g₀ 2 (3 : ℝ) U‖ +
            Clow * ‖ccTensorToHs (I := I) (M := M) g₀ 2 (2 : ℝ) U‖ := by
  obtain ⟨Ctop, hCtop, htop⟩ :=
    exists_ccTensorToHs_operatorFieldApply_iteratedCovGrad_le hDim g₀ 2 2 2 1
      (σ := 3) (τ := 1) (by decide) (by norm_num) (by norm_num)
  obtain ⟨Clow, hClow, hlow⟩ := fixed_curv_h1 (I := I) (M := M) hDim g₀
  refine ⟨Ctop, Clow, hCtop, hClow, ?_⟩
  intro T T' δ hδ_lt hδ δ' hδ'_lt hδ' U A hA hdevJet
  have htop' := htop
    (rhsTopPathIntegral (I := I) (M := M) g₀ T T'
        hδ_lt hδ hδ'_lt hδ' -
      deTurckMetricPrincipalDefectTotal (I := I) (M := M) g₀ g₀)
    U A hA hdevJet
  have hlow' := hlow U
  rw [top_path_split (I := I) (M := M) g₀ T T'
    hδ_lt hδ hδ'_lt hδ' U, ccTensorToHs_add]
  exact (norm_add_le _ _).trans (add_le_add htop' hlow')

theorem top_path_ball_h1
    (hDim : Module.finrank ℝ E = 3)
    (g₀ : SmoothRiemannianMetric I M) :
    ∃ ρ Ctop Clow : ℝ, 0 < ρ ∧ 0 ≤ Ctop ∧ 0 ≤ Clow ∧
      ∀ (T T' : SmoothCcTensor g₀ 0 2)
        {δ : ℝ} (hδ_lt : δ < 1)
        (hδ : metricCauchySchwarzBound g₀
          (ccTensorBilinSymm (I := I) g₀ T) δ)
        {δ' : ℝ} (hδ'_lt : δ' < 1)
        (hδ' : metricCauchySchwarzBound g₀
          (ccTensorBilinSymm (I := I) g₀ T') δ')
        {R : ℝ}, 0 ≤ R → R ≤ ρ →
        ‖ccTensorToHs (I := I) (M := M) g₀ 2 (2 : ℝ) T‖ ≤ R →
        ‖ccTensorToHs (I := I) (M := M) g₀ 2 (2 : ℝ) T'‖ ≤ R →
        ∀ U : SmoothCcTensor g₀ 0 2,
          ‖ccTensorToHs (I := I) (M := M) g₀ 2 (1 : ℝ)
            (operatorFieldApply (I := I) (M := M) g₀ 4 2
                (rhsTopPathIntegral (I := I) (M := M) g₀ T T'
                  hδ_lt hδ hδ'_lt hδ')
                (iteratedCovGrad (I := I) g₀ 0 2 2 U) -
              rawTensorConnLapSmooth (I := I) g₀ 0 2 U)‖ ≤
            Ctop * R * ‖ccTensorToHs (I := I) (M := M) g₀ 2 (3 : ℝ) U‖ +
              Clow * ‖ccTensorToHs (I := I) (M := M) g₀ 2 (2 : ℝ) U‖ := by
  obtain ⟨ρ, Cdev, hρ, hCdev, hdev⟩ :=
    top_path_dev_h2 (I := I) (M := M) hDim g₀
  obtain ⟨Capp, Clow, hCapp, hClow, happ⟩ :=
    top_path_h1 (I := I) (M := M) hDim g₀
  refine ⟨ρ, Capp * Cdev, Clow, hρ, mul_nonneg hCapp hCdev, hClow, ?_⟩
  intro T T' δ hδ_lt hδ δ' hδ'_lt hδ' R hR hRρ hT hT' U
  obtain ⟨_, hjet⟩ := hdev T T' hδ_lt hδ hδ'_lt hδ' hR hRρ hT hT'
  have hA : 0 ≤ Cdev * R := mul_nonneg hCdev hR
  have hbound := happ T T' hδ_lt hδ hδ'_lt hδ' U (Cdev * R)
    hA hjet
  simpa only [mul_assoc] using hbound

end DifferentialGeometry.Analysis.Spectral
