/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.Remainder.TameLipschitz.FirstOrderTermJetBounds
import ReasLib.Geometry.DifferentialGeometry.Analysis.Estimates.ProductBounds
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.OperatorField.Bounds.FiberNormJets
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Iterated.Linear
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.UniformChartBounds.FiberNorm.UniformBound
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.TensorHilbert.RicciDeTurck.Remainder.Coefficient.L2JetMoser
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.TensorHilbert.DeTurckLie.FirstOrderTerm.L2JetBound
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature

noncomputable section

open MeasureTheory Set Filter Topology Bundle Manifold DifferentialGeometry.Tensor0SBundle
    ContinuousLinearMap
open scoped ENNReal NNReal BigOperators Manifold ContDiff

namespace DifferentialGeometry.Analysis.Spectral

open DifferentialGeometry.TensorMetric (riemannianFiberNormSq)

open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Analysis.Sobolev
    DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Integral.L2

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral (traceHessianCoeff)
open DifferentialGeometry.PDE.DeTurck.RicciLinearization (metricPerturbationPath)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance instCompleteSpaceE_tame : CompleteSpace E :=
  FiniteDimensional.complete ℝ E

open DifferentialGeometry.Analysis.Parabolic.TensorSpectral (deTurckLieFirstOrderCoeff)

open DifferentialGeometry.PDE.DeTurck.RicciLinearization (convexPerturbation)

open DifferentialGeometry.TensorMetric
open DifferentialGeometry.PDE.DeTurck.RicciLinearization
  (metricPerturbationPath_bounds iteratedCovGrad_convexPerturbation_norm_sq_le)

/-- One set of constants controls the fibre, all covariant derivatives along
the metric path, and the derivatives within the prescribed Sobolev ball. -/
theorem deTurckLieFirstOrderCoeff_path_bounds
    (g₀ g_bg : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ (Λ : ℝ) (K L : ℕ → ℝ), 0 ≤ Λ ∧ (∀ i, 0 ≤ K i) ∧ (∀ i, 0 ≤ L i) ∧
      ∀ (T T' : SmoothCcTensor g₀ 0 2)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀)
        (hδ : metricCauchySchwarzBound g₀ (ccTensorBilinSymm g₀ T) δ)
        {δ' : ℝ} (_hδ'_le : δ' ≤ δ₀)
        (hδ' : metricCauchySchwarzBound g₀ (ccTensorBilinSymm g₀ T') δ'),
        (∀ j ≤ a + 2, ‖iteratedCovGrad g₀ 0 2 j T‖ ≤ R) →
        (∀ j ≤ a + 2, ‖iteratedCovGrad g₀ 0 2 j T'‖ ≤ R) →
        ∀ s ∈ Set.Icc (0 : ℝ) 1,
          let Z := deTurckLieFirstOrderCoeff g₀ (metricPerturbationPath g₀ T T' hδ hδ' s) g_bg
          (∀ x, riemannianFiberNormSq g₀ 3 2 x (Z.toSection x) ≤ Λ) ∧
          (∀ i, ‖iteratedCovGrad g₀ 3 2 i Z‖ ^ 2 ≤
            K i * (1 + ∑ j ∈ Finset.range (i + 2),
              (‖iteratedCovGrad g₀ 0 2 j T‖ ^ 2 + ‖iteratedCovGrad g₀ 0 2 j T'‖ ^ 2))) ∧
          (∀ i ≤ a, ‖iteratedCovGrad g₀ 3 2 i Z‖ ^ 2 ≤ L i) := by
  classical
  obtain ⟨Λcom, hΛcom, hLich⟩ :=
    Analysis.Parabolic.TensorSpectral.exists_ricci_hessian_trace_bound_on_metricPerturbationPath
      g₀ hδ₀
  obtain ⟨Q, hQ0, hQ⟩ := pAO_traceHessian_jetSum_tame g₀ a ha_super hR hδ₀
  obtain ⟨F, hF0, hF⟩ := pAO_connectionDifferenceSection_jetL2_tame g₀ a ha_super hR hδ₀
  obtain ⟨B, hB0, hB⟩ :=
    pAO_deTurckLieFirstOrderBackgroundCoefficient_jetL2_tame g₀ g_bg a ha_super hR hδ₀
  obtain ⟨Λc, _, hΛc, _, hc⟩ := lieFirstOrder_connectionDifference_bounds g₀ a ha_super hR hδ₀
  obtain ⟨Λb, _, hΛb, _, hb⟩ := lieFirstOrder_backgroundCoefficient_bounds g₀ g_bg a ha_super hR hδ₀
  let D := deTurckLieFirstOrderBackgroundConnectionDifference g₀ g₀ g_bg
  obtain ⟨Λd, hΛd, hd⟩ := exists_bound_riemannianFiberNormSq_smoothCcTensor g₀ 1 2 D
  obtain ⟨C2, hC20, hC2⟩ := exists_operatorFieldComposition_l2_tame g₀ 3 4 2
  let Λg := 2 * Λc + 2 * Λd
  let G := fun j => 2 * F j + 2 * ‖iteratedCovGrad g₀ 1 2 j D‖ ^ 2
  have hΛg : 0 ≤ Λg := by unfold Λg; positivity
  have hG0 : ∀ j, 0 ≤ G j := fun j =>
    add_nonneg (mul_nonneg (by norm_num) (hF0 j)) (mul_nonneg (by norm_num) (sq_nonneg _))
  let d := (Module.finrank ℝ E : ℝ) ^ 2
  let L := fun A => Real.sqrt (Λcom * (d * A))
  let J := fun (A : ℝ) (H : ℕ → ℝ) i =>
    Real.sqrt (diagonalGridGrowthFactor (E := E) i * (C2 i *
      (d * A * Q i + Λcom * (d * ∑ j ∈ Finset.range (i + 1), H j))))
  let K := fun i => (11 * J Λc F i + 2 * J Λb B i + J Λg G i) ^ 2
  refine ⟨(11 * L Λc + 2 * L Λb + L Λg) ^ 2, K,
    fun i => K i * (1 + ((i + 2 : ℕ) : ℝ) * R ^ 2), sq_nonneg _,
    fun _ => sq_nonneg _, fun i => mul_nonneg (sq_nonneg _) (by positivity), ?_⟩
  intro T T' δ hδ_le hδ δ' hδ'_le hδ' hT hT' s hs
  let g₁ := metricPerturbationPath g₀ T T' hδ hδ' s
  let P := convexPerturbation g₀ T T' s
  let W := fun i => 1 + ∑ j ∈ Finset.range (i + 2), ‖iteratedCovGrad g₀ 0 2 j P‖ ^ 2
  have hW1 (i) : 1 ≤ W i := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hWmono : Monotone W := fun i j hij => add_le_add le_rfl
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega : i + 2 ≤ j + 2))
      (fun _ _ _ => sq_nonneg _))
  obtain ⟨htie, hδP_le, hδP, hPball⟩ :=
    metricPerturbationPath_bounds hδ₀ hδ_le hδ'_le hδ hδ' hT hT' hs
  by_cases hM : Nonempty M
  · have hδP0 := hδP.nonneg hM.some
    have hcom (x : M) : riemannianFiberNormSq g₀ 4 2 x ((traceHessianCoeff g₀ g₁).toSection x) ≤ Λcom :=
      (hLich T T' hδ_le hδ hδ'_le hδ' s hs x).2
    have htr (i) : ∑ n ∈ Finset.range (i + 1),
        ‖iteratedCovGrad g₀ 4 2 n (traceHessianCoeff g₀ g₁)‖ ^ 2 ≤ Q i * W i :=
      (hQ g₁ P htie hδP_le hδP0 hδP hPball i).trans
        (mul_le_mul_of_nonneg_left (add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono (Nat.le_succ _)) (fun _ _ _ => sq_nonneg _))) (hQ0 i))
    have pieces (Ψ : SmoothCcTensor g₀ 1 2) (A : ℝ) (H : ℕ → ℝ) (hA : 0 ≤ A)
        (hH : ∀ j, 0 ≤ H j) (h0 : ∀ x, riemannianFiberNormSq g₀ 1 2 x (Ψ.toSection x) ≤ A)
        (hjet : ∀ j, ‖iteratedCovGrad g₀ 1 2 j Ψ‖ ^ 2 ≤ H j * W j)
        (σ : Equiv.Perm (Fin 4)) (ρ : Equiv.Perm (Fin 3)) (i : ℕ) :
        (∀ x, Real.sqrt (riemannianFiberNormSq g₀ 3 2 x
          ((deTurckLieTraceCoeffPiece g₀ g₁ σ ρ Ψ).toSection x)) ≤ L A) ∧
        ‖iteratedCovGrad g₀ 3 2 i (deTurckLieTraceCoeffPiece g₀ g₁ σ ρ Ψ)‖ ≤
          J A H i * Real.sqrt (W i) := by
      have hsum : ∑ j ∈ Finset.range (i + 1), ‖iteratedCovGrad g₀ 1 2 j Ψ‖ ^ 2 ≤
          (∑ j ∈ Finset.range (i + 1), H j) * W i := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun j hj => (hjet j).trans
          (mul_le_mul_of_nonneg_left (hWmono (Nat.le_of_lt_succ (Finset.mem_range.mp hj))) (hH j))
      obtain ⟨hpt, hsq⟩ := lieFirstOrderPiece_jet_bounds g₀ g₁ σ ρ Ψ i C2 hC2 Λcom A
        (Q i) _ (W i) hΛcom hA hcom h0 (htr i) hsum
      refine ⟨fun x => Real.sqrt_le_sqrt (hpt x), ?_⟩
      rw [← Real.sqrt_mul' _ (zero_le_one.trans (hW1 i))]
      exact Real.le_sqrt_of_sq_le hsq
    have hcd := (hc g₁ P htie hδP_le hδP0 hδP hPball).1
    have hcdJ := hF g₁ P htie hδP_le hδP0 hδP hPball
    have hc' := pieces (connectionDifferenceSection g₁ g₀) Λc F hΛc hF0 hcd hcdJ
    have hb' := pieces (deTurckLieFirstOrderBackgroundCoefficient g₀ g₁ g_bg) Λb B hΛb hB0
      (hb g₁ P htie hδP_le hδP0 hδP hPball).1 (hB g₁ P htie hδP_le hδP0 hδP hPball)
    have hg' := pieces (deTurckLieFirstOrderBackgroundConnectionDifference g₀ g₁ g_bg)
      Λg G hΛg hG0 (by
        intro x
        rw [lieFirstOrder_connectionDifferenceBackground_decomp]
        exact (lieFirstOrder_riemannianFiberNormSq_toSection_add_le g₀ 1 2 _ _ x).trans
          (add_le_add (by gcongr; exact hcd x) (by gcongr; exact hd x))) (by
        intro j
        rw [lieFirstOrder_connectionDifferenceBackground_decomp]
        refine (lieFirstOrder_normSq_iteratedCovGrad_add_le g₀ 1 2 j _ _).trans ?_
        unfold G
        rw [add_mul, mul_assoc, mul_assoc]
        exact add_le_add (mul_le_mul_of_nonneg_left (hcdJ j) (by norm_num))
          (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (sq_nonneg _) (hW1 j)) (by norm_num)))
    have hjet (i) : ‖iteratedCovGrad g₀ 3 2 i (deTurckLieFirstOrderCoeff g₀ g₁ g_bg)‖ ^ 2 ≤
        K i * W i := by
      have h := deTurckLieFirstOrderCoeff_le g₀ g₁ g_bg
        (fun Z => ‖iteratedCovGrad g₀ 3 2 i Z‖)
        (fun X Y => by rw [iteratedCovGrad_add]; exact norm_add_le _ _)
        (fun X Y => by rw [iteratedCovGrad_sub]; exact norm_sub_le _ _)
        (fun σ ρ => (hc' σ ρ i).2) (fun σ => (hb' σ (Equiv.refl _) i).2)
        (hg' lieFirstOrderSigmaC lieFirstOrderRhoSlot0 i).2
      rw [← mul_assoc, ← mul_assoc, ← add_mul, ← add_mul] at h
      have hsq := pow_le_pow_left₀ (norm_nonneg _) h 2
      rwa [mul_pow, Real.sq_sqrt (zero_le_one.trans (hW1 i))] at hsq
    refine ⟨?_, ?_, ?_⟩
    · intro x
      have h := deTurckLieFirstOrderCoeff_le g₀ g₁ g_bg
        (fun Z => Real.sqrt (riemannianFiberNormSq g₀ 3 2 x (Z.toSection x)))
        (fun X Y => by rw [SmoothCcTensor.toSection_add]; exact sqrt_riemannianFiberNormSq_add_le g₀ 3 2 x _ _)
        (fun X Y => by rw [SmoothCcTensor.toSection_sub]; exact sqrt_riemannianFiberNormSq_sub_le g₀ 3 2 x _ _)
        (fun σ ρ => (hc' σ ρ 0).1 x) (fun σ => (hb' σ (Equiv.refl _) 0).1 x)
        ((hg' lieFirstOrderSigmaC lieFirstOrderRhoSlot0 0).1 x)
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
      rwa [Real.sq_sqrt (riemannianFiberNormSq_nonneg _ _ _ _ _)] at hsq
    · intro i
      exact (hjet i).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
        (Finset.sum_le_sum fun j _ => iteratedCovGrad_convexPerturbation_norm_sq_le g₀ T T' hs j))
        (sq_nonneg _))
    · intro i hi
      refine (hjet i).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (sq_nonneg _))
      simpa only [Finset.sum_const, nsmul_eq_mul, Finset.card_range] using
        (Finset.sum_le_sum (s := Finset.range (i + 2)) fun j hj =>
          pow_le_pow_left₀ (norm_nonneg _) (hPball j (by have := Finset.mem_range.mp hj; omega)) 2)
  · have := not_nonempty_iff.mp hM
    refine ⟨fun x => (isEmptyElim x), ?_, ?_⟩
    · intro i
      rw [SmoothCcTensor.norm_eq_zero_of_isEmpty, zero_pow (by decide : 2 ≠ 0)]
      unfold K
      positivity
    · intro i _
      rw [SmoothCcTensor.norm_eq_zero_of_isEmpty, zero_pow (by decide : 2 ≠ 0)]
      unfold K
      positivity

end DifferentialGeometry.Analysis.Spectral

end
