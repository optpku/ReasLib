/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.Coefficients
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.TensorHilbert.RicciDeTurck.Remainder.CovariantOrderTerms.OrderOneKoszulTameEnvelope

open DifferentialGeometry.TensorMetric
  (riemannianFiberNormSq riemannianFiberNormSq_add_le riemannianFiberNormSq_eq_tensorInnerPointwise
    riemannianFiberNormSq_nonneg riemannianFiberNormSq_sub_le tensorInnerPointwise_smul_left
    tensorInnerPointwise_smul_right)
open DifferentialGeometry.Geometry.Connection.Realization
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold Set Filter DifferentialGeometry.Tensor0SBundle MeasureTheory
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace TensorSpectral

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2

open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Analysis.Sobolev
    DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Analysis.Spectral.DeTurck
open DifferentialGeometry.PDE.DeTurck.RicciLinearization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

private lemma fourTrace_le_mul_one_add {a w : ℝ} (ha : 0 ≤ a) (hw : 0 ≤ w) :
    a ≤ a * (1 + w) := by
  nlinarith [mul_nonneg ha hw]

private lemma fourTrace_sq_add_tame {u v A D T : ℝ}
    (hu2 : u ^ 2 ≤ A * T) (hv2 : v ^ 2 ≤ D * T) :
    (u + v) ^ 2 ≤ (2 * A + 2 * D) * T := by
  nlinarith [sq_nonneg (u - v)]

theorem ricciCometricFourTraceCastG0_order0sup_perOrder_l2_tameEnvelope
    (g₀ : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ (Λ : ℝ) (K : ℕ → ℝ), 0 ≤ Λ ∧ (∀ q, 0 ≤ K q) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀)
        (_hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P) δ)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w),
        (∀ j : ℕ, j ≤ a + 2 → ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ≤ R) →
        (∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ 4 2 x
            ((ricciCometricFourTraceCastG0 (I := I) g₀ g₁).toSection x) ≤ Λ ^ 2) ∧
        ∀ (q : ℕ),
          ‖iteratedCovGrad (I := I) g₀ 4 2 q
              (ricciCometricFourTraceCastG0 (I := I) g₀ g₁)‖ ^ 2 ≤
            K q * (1 + ∑ j ∈ Finset.range (q + 2),
              ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) := by
  classical
  set Φ : SmoothCcTensor g₀ 4 2 := pureTrace g₀ g₀ 2 with hΦ_def
  obtain ⟨C_base, hC_base_nn, hC_base⟩ :=
    exists_metricComparisonDifferenceEndomorphismField_covariant_jet_bound
      (I := I) (M := M) g₀ hδ₀
  obtain ⟨K_t, hK_t_nn, hK_t⟩ :=
    antidiagonalTupleGrid_integral_ballUniform_tameWindow (I := I) (M := M) g₀ a ha_super hR
  have hSΦ_ex : ∀ i : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g₀ 4 (2 + i) x
        ((iteratedCovGrad (I := I) g₀ 4 2 i Φ).toSection x) ≤ K :=
    fun i => exists_bound_riemannianFiberNormSq_smoothCcTensor (I := I) (M := M) g₀ 4 (2 + i)
      (iteratedCovGrad (I := I) g₀ 4 2 i Φ)
  choose SΦ hSΦ_nn hSΦ using hSΦ_ex
  set fr : ℝ := (Module.finrank ℝ E : ℝ) with hfr_def
  have hfr_nn : (0 : ℝ) ≤ fr := by rw [hfr_def]; exact Nat.cast_nonneg _
  have hfr3_nn : (0 : ℝ) ≤ fr ^ 3 := pow_nonneg hfr_nn 3
  set KW : ℕ → ℝ := fun q => fr ^ 3 * C_base q * K_t q with hKW_def
  have hKW_nn : ∀ q, 0 ≤ KW q := by
    intro q
    simp only [hKW_def]
    exact mul_nonneg (mul_nonneg hfr3_nn (hC_base_nn q)) (hK_t_nn q)
  set KD : ℕ → ℝ := fun l => diagonalGridGrowthFactor (E := E) l *
    (∑ i' ∈ Finset.range (l + 1), SΦ i') * (∑ q ∈ Finset.range (l + 1), KW q) with hKD_def
  have hKD_nn : ∀ l, 0 ≤ KD l := by
    intro l
    simp only [hKD_def]
    exact mul_nonneg (mul_nonneg (diagonalGridGrowthFactor_nonneg _)
      (Finset.sum_nonneg (fun i' _ => hSΦ_nn i'))) (Finset.sum_nonneg (fun q _ => hKW_nn q))
  set aL : ℕ → ℝ := fun l => ‖iteratedCovGrad (I := I) g₀ 4 2 l Φ‖ ^ 2 with haL_def
  have haL_nn : ∀ l, 0 ≤ aL l := by
    intro l; simp only [haL_def]; positivity
  set ΛT2 : ℝ := fr ^ 3 * C_base 0 with hΛT2_def
  have hΛT2_nn : 0 ≤ ΛT2 := by
    simp only [hΛT2_def]; exact mul_nonneg hfr3_nn (hC_base_nn 0)
  set Spure : ℝ := 2 * SΦ 0 + 2 * (SΦ 0 * ΛT2) with hSpure_def
  have hSpure_nn : 0 ≤ Spure := by
    simp only [hSpure_def]
    have h1 := hSΦ_nn 0
    have h2 : 0 ≤ SΦ 0 * ΛT2 := mul_nonneg (hSΦ_nn 0) hΛT2_nn
    linarith
  have h4nn : (0 : ℝ) ≤ 4 * Spure := by linarith
  refine ⟨Real.sqrt (4 * Spure), fun q => 4 * (2 * aL q + 2 * KD q),
    Real.sqrt_nonneg _, fun q => by linarith [haL_nn q, hKD_nn q], ?_⟩
  intro g₁ P δ hδ_le hδ htie hPball
  have hwin1_nn : ∀ q : ℕ, 0 ≤ ∑ j ∈ Finset.range (q + 1),
      ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2 :=
    fun q => Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hwin2_nn : ∀ q : ℕ, 0 ≤ ∑ j ∈ Finset.range (q + 2),
      ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2 :=
    fun q => Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hwmono : ∀ q : ℕ, (∑ j ∈ Finset.range (q + 1),
        ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) ≤
      ∑ j ∈ Finset.range (q + 2), ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2 :=
    fun q => Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (by omega)) (fun j _ _ => sq_nonneg _)
  set pureF : SmoothCcTensor g₀ 4 2 :=
    pureTrace g₀ g₁ 2 with hpureF_def
  by_cases hMne : Nonempty M
  · obtain ⟨x₀⟩ := hMne
    have hδ0 : 0 ≤ δ := by
      obtain ⟨v, hv⟩ : ∃ v : TangentSpace I x₀, v ≠ 0 := by
        have : Nontrivial (TangentSpace I x₀) := by
          have hfr' : 0 < Module.finrank ℝ (TangentSpace I x₀) := by
            have heq : Module.finrank ℝ (TangentSpace I x₀) = Module.finrank ℝ E := rfl
            rw [heq]; exact Nat.pos_of_ne_zero (NeZero.ne _)
          exact Module.nontrivial_of_finrank_pos hfr'
        exact exists_ne 0
      have hpos : 0 < g₀.inner x₀ v v := g₀.pos x₀ v hv
      have hbound := hδ x₀ v v
      have hsqrt_pos : 0 < Real.sqrt (g₀.inner x₀ v v) := Real.sqrt_pos.mpr hpos
      have habs_nn : 0 ≤ |ccTensorBilinSymm (I := I) g₀ P x₀ v v| := abs_nonneg _
      by_contra hδc
      have hδc' : δ < 0 := lt_of_not_ge hδc
      have hrhs_neg : δ * Real.sqrt (g₀.inner x₀ v v) * Real.sqrt (g₀.inner x₀ v v) < 0 := by
        have h1 : δ * Real.sqrt (g₀.inner x₀ v v) < 0 := mul_neg_of_neg_of_pos hδc' hsqrt_pos
        exact mul_neg_of_neg_of_pos h1 hsqrt_pos
      linarith [le_trans habs_nn hbound]
    set W : SmoothCcTensor g₀ 4 4 :=
      slotInsertEndoCc (I := I) (M := M) g₀ 3 (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁)
      with hW_def
    have hid : pureF = Φ + ccOperatorFieldComp (I := I) (M := M) g₀ 4 4 2 Φ W := by
      have h := (pureTrace_split g₀ g₁ 2).trans (add_comm _ _)
      rw [← hpureF_def, ← hΦ_def, ← hW_def] at h
      exact h
    have hΛT : ∀ x : M,
        riemannianFiberNormSq (I := I) (M := M) g₀ 4 4 x (W.toSection x) ≤ ΛT2 := by
      intro x
      have h1 := riemannianFiberNormSq_iteratedCovGrad_slotInsertEndoCc_le_endo (I := I) g₀ 3
        (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁) 0 x
      simp only [iteratedCovGrad_zero] at h1
      rw [← hW_def, ← hfr_def] at h1
      have h2 := hC_base g₁ P htie hδ_le hδ0 hδ 0 x
      simp only [iteratedCovGrad_zero] at h2
      have hgrid0 : (∑ n ∈ Finset.range (0 + 1), ∑ e ∈ Finset.Nat.antidiagonalTuple n 0,
          ∏ m : Fin n, riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
            ((iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x)) = 1 := by
        simp
      rw [hgrid0, mul_one] at h2
      calc riemannianFiberNormSq (I := I) (M := M) g₀ 4 4 x (W.toSection x)
          ≤ fr ^ 3 * riemannianFiberNormSq (I := I) (M := M) g₀ 1 1 x
              ((slotInsertEndoCc (I := I) (M := M) g₀ 0
                (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁)).toSection x) := h1
        _ ≤ fr ^ 3 * C_base 0 := mul_le_mul_of_nonneg_left h2 hfr3_nn
        _ = ΛT2 := hΛT2_def.symm
    have hstep2 : ∀ q : ℕ,
        ‖iteratedCovGrad (I := I) g₀ 4 4 q W‖ ^ 2 ≤
          KW q * (1 + ∑ j ∈ Finset.range (q + 1),
            ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) := by
      intro q
      obtain ⟨hgi, hgb⟩ := hK_t P hPball q
      have hpt : ∀ x : M,
          riemannianFiberNormSq (I := I) (M := M) g₀ 4 (4 + q) x
              ((iteratedCovGrad (I := I) g₀ 4 4 q W).toSection x) ≤
            fr ^ 3 * C_base q *
              (∑ n ∈ Finset.range (q + 1), ∑ e ∈ Finset.Nat.antidiagonalTuple n q,
                ∏ m : Fin n, riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
                  ((iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x)) := by
        intro x
        have h1 := riemannianFiberNormSq_iteratedCovGrad_slotInsertEndoCc_le_endo (I := I) g₀ 3
          (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁) q x
        rw [← hW_def, ← hfr_def] at h1
        have h2 := hC_base g₁ P htie hδ_le hδ0 hδ q x
        calc riemannianFiberNormSq (I := I) (M := M) g₀ 4 (4 + q) x
              ((iteratedCovGrad (I := I) g₀ 4 4 q W).toSection x)
            ≤ fr ^ 3 * riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + q) x
                ((iteratedCovGrad (I := I) g₀ 1 1 q
                  (slotInsertEndoCc (I := I) (M := M) g₀ 0
                    (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁))).toSection x) := h1
          _ ≤ fr ^ 3 * (C_base q *
                (∑ n ∈ Finset.range (q + 1), ∑ e ∈ Finset.Nat.antidiagonalTuple n q,
                  ∏ m : Fin n, riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
                    ((iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x))) :=
              mul_le_mul_of_nonneg_left h2 hfr3_nn
          _ = fr ^ 3 * C_base q *
                (∑ n ∈ Finset.range (q + 1), ∑ e ∈ Finset.Nat.antidiagonalTuple n q,
                  ∏ m : Fin n, riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
                    ((iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x)) := by ring
      have hint : MeasureTheory.Integrable
          (fun x => fr ^ 3 * C_base q *
            (∑ n ∈ Finset.range (q + 1), ∑ e ∈ Finset.Nat.antidiagonalTuple n q,
              ∏ m : Fin n, riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
                ((iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x)))
          (riemannianVolumeMeasure (I := I) (M := M) g₀) := hgi.const_mul _
      have hkey := normSq_le_integral_of_pointwise_fiberNormSq_le_rs (I := I) (M := M) g₀ 4 (4 + q)
        (iteratedCovGrad (I := I) g₀ 4 4 q W) _ hint hpt
      refine le_trans hkey ?_
      rw [MeasureTheory.integral_const_mul]
      calc fr ^ 3 * C_base q *
              (∫ x, ∑ n ∈ Finset.range (q + 1), ∑ e ∈ Finset.Nat.antidiagonalTuple n q,
                ∏ m : Fin n, riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
                  ((iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x)
                ∂(riemannianVolumeMeasure (I := I) (M := M) g₀))
          ≤ fr ^ 3 * C_base q * (K_t q * (1 + ∑ j ∈ Finset.range (q + 1),
              ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left hgb (mul_nonneg hfr3_nn (hC_base_nn q))
        _ = KW q * (1 + ∑ j ∈ Finset.range (q + 1),
              ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) := by
            simp only [hKW_def]; ring
    have hstep3 : ∀ l : ℕ,
        ‖iteratedCovGrad (I := I) g₀ 4 2 l (ccOperatorFieldComp (I := I) (M := M) g₀ 4 4 2 Φ W)‖ ^ 2
          ≤
          KD l * (1 + ∑ j ∈ Finset.range (l + 1),
            ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) := by
      intro l
      have hpt : ∀ x : M,
          riemannianFiberNormSq (I := I) (M := M) g₀ 4 (2 + l) x
              ((iteratedCovGrad (I := I) g₀ 4 2 l
                (ccOperatorFieldComp (I := I) (M := M) g₀ 4 4 2 Φ W)).toSection x) ≤
            (diagonalGridGrowthFactor (E := E) l * (∑ i' ∈ Finset.range (l + 1), SΦ i')) *
              (∑ q ∈ Finset.range (l + 1),
                riemannianFiberNormSq (I := I) (M := M) g₀ 4 (4 + q) x
                  ((iteratedCovGrad (I := I) g₀ 4 4 q W).toSection x)) := by
        intro x
        refine le_trans
          (riemannianFiberNormSq_iteratedCovGrad_comp_diagonalProductGrid_le
          (I := I) (M := M) g₀ l 4 4 2 Φ W x) ?_
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (diagonalGridGrowthFactor_nonneg _)
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum (fun i' _ => ?_)
        refine mul_le_mul (hSΦ i' x) ?_
          (Finset.sum_nonneg (fun q _ => riemannianFiberNormSq_nonneg _ _ _ _ _)) (hSΦ_nn i')
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_
          (fun q _ _ => riemannianFiberNormSq_nonneg _ _ _ _ _)
        intro q hq
        rw [Finset.mem_range] at hq ⊢
        omega
      have hint : MeasureTheory.Integrable
          (fun x => (diagonalGridGrowthFactor (E := E) l * (∑ i' ∈ Finset.range (l + 1), SΦ i')) *
            (∑ q ∈ Finset.range (l + 1),
              riemannianFiberNormSq (I := I) (M := M) g₀ 4 (4 + q) x
                ((iteratedCovGrad (I := I) g₀ 4 4 q W).toSection x)))
          (riemannianVolumeMeasure (I := I) (M := M) g₀) := by
        apply MeasureTheory.Integrable.const_mul
        apply MeasureTheory.integrable_finsetSum
        intro q _
        exact integrable_riemannianFiberNormSq_toSection (I := I) (M := M) g₀ 4 (4 + q)
          (iteratedCovGrad (I := I) g₀ 4 4 q W)
      have hkey := normSq_le_integral_of_pointwise_fiberNormSq_le_rs (I := I) (M := M) g₀ 4 (2 + l)
        (iteratedCovGrad (I := I) g₀ 4 2 l (ccOperatorFieldComp (I := I) (M := M) g₀ 4 4 2 Φ W)) _
          hint hpt
      refine le_trans hkey ?_
      rw [MeasureTheory.integral_const_mul,
        MeasureTheory.integral_finsetSum _ (fun q _ =>
          integrable_riemannianFiberNormSq_toSection (I := I) (M := M) g₀ 4 (4 + q)
            (iteratedCovGrad (I := I) g₀ 4 4 q W))]
      have hconv : ∀ q ∈ Finset.range (l + 1),
          (∫ x, riemannianFiberNormSq (I := I) (M := M) g₀ 4 (4 + q) x
              ((iteratedCovGrad (I := I) g₀ 4 4 q W).toSection x)
            ∂(riemannianVolumeMeasure (I := I) (M := M) g₀)) =
          ‖iteratedCovGrad (I := I) g₀ 4 4 q W‖ ^ 2 := by
        intro q _
        rw [SmoothCcTensor.norm_def,
          tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs (I := I) (M := M) g₀ 4 (4 + q)
            (iteratedCovGrad (I := I) g₀ 4 4 q W)]
      rw [Finset.sum_congr rfl hconv]
      have hWsum : ∑ q ∈ Finset.range (l + 1), ‖iteratedCovGrad (I := I) g₀ 4 4 q W‖ ^ 2 ≤
          (∑ q ∈ Finset.range (l + 1), KW q) *
            (1 + ∑ j ∈ Finset.range (l + 1),
              ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum (fun q hq => ?_)
        refine le_trans (hstep2 q) ?_
        refine mul_le_mul_of_nonneg_left ?_ (hKW_nn q)
        have hsub : ∑ j ∈ Finset.range (q + 1),
              ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2 ≤
            ∑ j ∈ Finset.range (l + 1),
              ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2 := by
          refine Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.range_mono ?_) (fun j _ _ => sq_nonneg _)
          rw [Finset.mem_range] at hq
          omega
        linarith
      calc (diagonalGridGrowthFactor (E := E) l * (∑ i' ∈ Finset.range (l + 1), SΦ i')) *
              (∑ q ∈ Finset.range (l + 1), ‖iteratedCovGrad (I := I) g₀ 4 4 q W‖ ^ 2)
          ≤ (diagonalGridGrowthFactor (E := E) l * (∑ i' ∈ Finset.range (l + 1), SΦ i')) *
              ((∑ q ∈ Finset.range (l + 1), KW q) *
                (1 + ∑ j ∈ Finset.range (l + 1),
                  ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left hWsum
              (mul_nonneg (diagonalGridGrowthFactor_nonneg _) (Finset.sum_nonneg (fun i' _ => hSΦ_nn i')))
        _ = KD l * (1 + ∑ j ∈ Finset.range (l + 1),
              ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) := by
            simp only [hKD_def]; ring
    have hpure_tame : ∀ l : ℕ,
        ‖iteratedCovGrad (I := I) g₀ 4 2 l pureF‖ ^ 2 ≤
          (2 * aL l + 2 * KD l) * (1 + ∑ j ∈ Finset.range (l + 1),
            ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) := by
      intro l
      rw [hid, iteratedCovGrad_add (I := I) g₀ 4 2 l Φ
        (ccOperatorFieldComp (I := I) (M := M) g₀ 4 4 2 Φ W)]
      have haLl : ‖iteratedCovGrad (I := I) g₀ 4 2 l Φ‖ ^ 2 ≤
          aL l * (1 + ∑ j ∈ Finset.range (l + 1),
            ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) := by
        have h1 : aL l = ‖iteratedCovGrad (I := I) g₀ 4 2 l Φ‖ ^ 2 := by simp only [haL_def]
        rw [← h1]
        exact fourTrace_le_mul_one_add (haL_nn l) (hwin1_nn l)
      have hsq := pow_le_pow_left₀ (norm_nonneg (iteratedCovGrad (I := I) g₀ 4 2 l Φ +
          iteratedCovGrad (I := I) g₀ 4 2 l (ccOperatorFieldComp (I := I) (M := M) g₀ 4 4 2 Φ W)))
        (norm_add_le (iteratedCovGrad (I := I) g₀ 4 2 l Φ)
          (iteratedCovGrad (I := I) g₀ 4 2 l (ccOperatorFieldComp (I := I) (M := M) g₀ 4 4 2 Φ W)))
            2
      exact hsq.trans (fourTrace_sq_add_tame haLl (hstep3 l))
    refine ⟨?_, ?_⟩
    · intro x
      rw [Real.sq_sqrt h4nn]
      have hpure0 : riemannianFiberNormSq (I := I) (M := M) g₀ 4 2 x
          (pureF.toSection x) ≤ Spure := by
        have hxid : pureF.toSection x = Φ.toSection x
            + (ccOperatorFieldComp (I := I) (M := M) g₀ 4 4 2 Φ W).toSection x := by
          rw [hid, SmoothCcTensor.toSection_add, ContMDiffSection.coe_add, Pi.add_apply]
        rw [hxid]
        refine le_trans (riemannianFiberNormSq_add_le (I := I) (M := M) g₀ 4 2 x
          (Φ.toSection x) ((ccOperatorFieldComp (I := I) (M := M) g₀ 4 4 2 Φ W).toSection x)) ?_
        have hΦ0 : riemannianFiberNormSq (I := I) (M := M) g₀ 4 2 x (Φ.toSection x) ≤ SΦ 0 := by
          have h := hSΦ 0 x
          simp only [iteratedCovGrad_zero] at h
          exact h
        have hD0 : riemannianFiberNormSq (I := I) (M := M) g₀ 4 2 x
            ((ccOperatorFieldComp (I := I) (M := M) g₀ 4 4 2 Φ W).toSection x) ≤ SΦ 0 * ΛT2 := by
          refine le_trans (riemannianFiberNormSq_compRS_le_mul (I := I) (M := M) g₀ 4 4 2 x
            (Φ.toSection x) (W.toSection x)) ?_
          exact mul_le_mul hΦ0 (hΛT x) (riemannianFiberNormSq_nonneg _ _ _ _ _) (hSΦ_nn 0)
        simp only [hSpure_def]
        linarith
      have h := riemannianFiberNormSq_iteratedCovGrad_ricciFourTraceCombination_le g₀ pureF 0 x
      simp only [iteratedCovGrad_zero] at h
      exact h.trans (mul_le_mul_of_nonneg_left hpure0 (by norm_num))
    · intro q
      have hKq_nn : 0 ≤ 2 * aL q + 2 * KD q := by linarith [haL_nn q, hKD_nn q]
      refine (norm_sq_iteratedCovGrad_ricciFourTraceCombination_le g₀ pureF q).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left ((hpure_tame q).trans
        (mul_le_mul_of_nonneg_left (add_le_add_right (hwmono q) 1) hKq_nn)) (by norm_num)
  · have hem : IsEmpty M := not_nonempty_iff.mp hMne
    refine ⟨fun x => (hem.false x).elim, ?_⟩
    intro q
    have hz : ‖iteratedCovGrad (I := I) g₀ 4 2 q
        (ricciCometricFourTraceCastG0 (I := I) g₀ g₁)‖ = 0 := by
      rw [SmoothCcTensor.norm_def, tensorL2Norm_def, tensorL2Inner,
        MeasureTheory.integral_of_isEmpty, Real.sqrt_zero]
    have hKq_nn : 0 ≤ 4 * (2 * aL q + 2 * KD q) := by linarith [haL_nn q, hKD_nn q]
    have hprod : 0 ≤ 4 * (2 * aL q + 2 * KD q) * (1 + ∑ j ∈ Finset.range (q + 2),
        ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) :=
      mul_nonneg hKq_nn (by linarith [hwin2_nn q])
    calc ‖iteratedCovGrad (I := I) g₀ 4 2 q
            (ricciCometricFourTraceCastG0 (I := I) g₀ g₁)‖ ^ 2
        = 0 := by rw [hz]; norm_num
      _ ≤ 4 * (2 * aL q + 2 * KD q) * (1 + ∑ j ∈ Finset.range (q + 2),
            ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) := hprod

theorem connectionDifferenceContravariantInsertionField_order0sup_perOrder_l2_tameEnvelope
    (g₀ : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ (Λ : ℝ) (K : ℕ → ℝ), 0 ≤ Λ ∧ (∀ l, 0 ≤ K l) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀)
        (_hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P) δ)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w),
        (∀ j : ℕ, j ≤ a + 2 → ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ≤ R) →
        (∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ 3 4 x
            ((connectionDifferenceContravariantInsertionField (I := I) g₀ g₁).toSection x) ≤ Λ ^ 2) ∧
        ∀ (l : ℕ),
          ‖iteratedCovGrad (I := I) g₀ 3 4 l
              (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)‖ ^ 2 ≤
            K l * (1 + ∑ j ∈ Finset.range (l + 2),
              ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) := by
  classical
  obtain ⟨CA, hCA_nn, hCA⟩ :=
    exists_riemannianFiberNormSq_iteratedCovGrad_connectionDifferenceSection_tgrid (I := I) (M := M) g₀ hδ₀
  obtain ⟨K_t, hK_t_nn, hK_t⟩ :=
    antidiagonalTupleGrid_integral_ballUniform_tameWindow (I := I) (M := M) g₀ a ha_super hR
  obtain ⟨Cemb, hCemb_nn, hCemb⟩ :=
    DifferentialGeometry.Analysis.Sobolev.exists_sum_fiberNormSq_iteratedCovGrad_le_l2Jet_sq g₀ 0 2 2 (a + 1) (by omega)
  set fr : ℝ := (Module.finrank ℝ E : ℝ) with hfr_def
  have hfr2_nn : (0 : ℝ) ≤ fr ^ 2 := sq_nonneg fr
  have hemb_nn : (0 : ℝ) ≤ Cemb ^ 2 * ((a : ℝ) + 2) * R ^ 2 := by positivity
  set Λ2 : ℝ := fr ^ 2 * CA 0 * (1 + Cemb ^ 2 * ((a : ℝ) + 2) * R ^ 2) with hΛ2_def
  have hΛ2_nn : 0 ≤ Λ2 := by
    simp only [hΛ2_def]
    exact mul_nonneg (mul_nonneg hfr2_nn (hCA_nn 0)) (by linarith)
  refine ⟨Real.sqrt Λ2, fun l => fr ^ 2 * CA l * (∑ k ∈ Finset.range (l + 2), K_t k),
    Real.sqrt_nonneg _,
    fun l => mul_nonneg (mul_nonneg hfr2_nn (hCA_nn l))
      (Finset.sum_nonneg (fun k _ => hK_t_nn k)), ?_⟩
  intro g₁ P δ hδ_le hδ htie hPball
  have hwin2_nn : ∀ l : ℕ, 0 ≤ ∑ j ∈ Finset.range (l + 2),
      ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2 :=
    fun l => Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  by_cases hMne : Nonempty M
  · obtain ⟨x₀⟩ := hMne
    have hδ0 : 0 ≤ δ := by
      obtain ⟨v, hv⟩ : ∃ v : TangentSpace I x₀, v ≠ 0 := by
        have : Nontrivial (TangentSpace I x₀) := by
          have hfr' : 0 < Module.finrank ℝ (TangentSpace I x₀) := by
            have heq : Module.finrank ℝ (TangentSpace I x₀) = Module.finrank ℝ E := rfl
            rw [heq]; exact Nat.pos_of_ne_zero (NeZero.ne _)
          exact Module.nontrivial_of_finrank_pos hfr'
        exact exists_ne 0
      have hpos : 0 < g₀.inner x₀ v v := g₀.pos x₀ v hv
      have hbound := hδ x₀ v v
      have hsqrt_pos : 0 < Real.sqrt (g₀.inner x₀ v v) := Real.sqrt_pos.mpr hpos
      have habs_nn : 0 ≤ |ccTensorBilinSymm (I := I) g₀ P x₀ v v| := abs_nonneg _
      by_contra hδc
      have hδc' : δ < 0 := lt_of_not_ge hδc
      have hrhs_neg : δ * Real.sqrt (g₀.inner x₀ v v) * Real.sqrt (g₀.inner x₀ v v) < 0 := by
        have h1 : δ * Real.sqrt (g₀.inner x₀ v v) < 0 := mul_neg_of_neg_of_pos hδc' hsqrt_pos
        exact mul_neg_of_neg_of_pos h1 hsqrt_pos
      linarith [le_trans habs_nn hbound]
    have hcore_pt : ∀ (l : ℕ) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g₀ 3 (4 + l) x
            ((iteratedCovGrad (I := I) g₀ 3 4 l
              (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)).toSection x) ≤
          fr ^ 2 * CA l * ∑ k ∈ Finset.range (l + 2),
            (∑ n ∈ Finset.range (k + 1), ∑ e ∈ Finset.Nat.antidiagonalTuple n k,
              ∏ m : Fin n, riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
                ((iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x)) := by
      intro l x
      refine (riemannianFiberNormSq_iteratedCovGrad_connectionDifferenceContravariantInsertionField_le
        g₀ g₁ l x).trans ?_
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hfr2_nn
      simpa only [Combinatorics.antidiagonalTupleGrid] using hCA g₁ P htie hδ_le hδ0 hδ l x
    refine ⟨?_, ?_⟩
    · intro x
      have h := hcore_pt 0 x
      simp only [iteratedCovGrad_zero, Nat.add_zero, Nat.zero_add] at h
      rw [Finset.sum_range_succ, Finset.sum_range_one] at h
      have hS0 : (∑ n ∈ Finset.range (0 + 1), ∑ e ∈ Finset.Nat.antidiagonalTuple n 0,
          ∏ m : Fin n, riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
            ((iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x)) = 1 := by
        simp
      have hS1_le : (∑ n ∈ Finset.range (1 + 1), ∑ e ∈ Finset.Nat.antidiagonalTuple n 1,
          ∏ m : Fin n, riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
            ((iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x)) ≤
          Cemb ^ 2 * ((a : ℝ) + 2) * R ^ 2 := by
        have hS1 : (∑ n ∈ Finset.range (1 + 1), ∑ e ∈ Finset.Nat.antidiagonalTuple n 1,
            ∏ m : Fin n, riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
              ((iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x)) =
            riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + 1) x
              ((iteratedCovGrad (I := I) g₀ 0 2 1 P).toSection x) := by
          rw [Finset.sum_range_succ, Finset.sum_range_one]
          simp only [Finset.Nat.antidiagonalTuple_zero_succ, Finset.univ_eq_empty,
            Finset.prod_empty, Finset.sum_const, Finset.card_empty, zero_nsmul,
            Finset.Nat.antidiagonalTuple_one, Nat.succ_eq_add_one, Nat.reduceAdd,
            Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.prod_singleton,
            Finset.sum_singleton, Matrix.cons_val_zero, iteratedCovGrad_succ, Nat.add_zero,
            iteratedCovGrad_zero, zero_add]
        rw [hS1]
        have hmem : riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + 1) x
            ((iteratedCovGrad (I := I) g₀ 0 2 1 P).toSection x) ≤
            ∑ m ∈ Finset.range 3, riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + m) x
              ((iteratedCovGrad (I := I) g₀ 0 2 m P).toSection x) :=
          Finset.single_le_sum
            (f := fun m => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + m) x
              ((iteratedCovGrad (I := I) g₀ 0 2 m P).toSection x))
            (fun m _ => riemannianFiberNormSq_nonneg _ _ _ _ _)
            (by norm_num : (1 : ℕ) ∈ Finset.range 3)
        refine le_trans hmem (le_trans (hCemb P x) ?_)
        have hsum_le : (∑ i ∈ Finset.range (a + 1 + 1),
            ‖iteratedCovGrad (I := I) g₀ 0 2 i P‖ ^ 2) ≤ ((a : ℝ) + 2) * R ^ 2 := by
          have hle : ∀ i ∈ Finset.range (a + 1 + 1),
              ‖iteratedCovGrad (I := I) g₀ 0 2 i P‖ ^ 2 ≤ R ^ 2 := by
            intro i hi
            rw [Finset.mem_range] at hi
            exact pow_le_pow_left₀ (norm_nonneg _) (hPball i (by omega)) 2
          refine le_trans (Finset.sum_le_sum hle) ?_
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          have hcast : ((a + 1 + 1 : ℕ) : ℝ) = (a : ℝ) + 2 := by push_cast; ring
          rw [hcast]
        calc Cemb ^ 2 * ∑ i ∈ Finset.range (a + 1 + 1),
                ‖iteratedCovGrad (I := I) g₀ 0 2 i P‖ ^ 2
            ≤ Cemb ^ 2 * (((a : ℝ) + 2) * R ^ 2) :=
              mul_le_mul_of_nonneg_left hsum_le (sq_nonneg Cemb)
          _ = Cemb ^ 2 * ((a : ℝ) + 2) * R ^ 2 := by ring
      rw [Real.sq_sqrt hΛ2_nn, hΛ2_def]
      rw [hS0] at h
      have hstep : fr ^ 2 * CA 0 *
          (1 + ∑ n ∈ Finset.range (1 + 1), ∑ e ∈ Finset.Nat.antidiagonalTuple n 1,
            ∏ m : Fin n, riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
              ((iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x)) ≤
          fr ^ 2 * CA 0 * (1 + Cemb ^ 2 * ((a : ℝ) + 2) * R ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith [hS1_le])
          (mul_nonneg hfr2_nn (hCA_nn 0))
      linarith [h, hstep]
    · intro l
      have hint_k : ∀ k : ℕ, MeasureTheory.Integrable
          (fun x => ∑ n ∈ Finset.range (k + 1), ∑ e ∈ Finset.Nat.antidiagonalTuple n k,
            ∏ m : Fin n, riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
              ((iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x))
          (riemannianVolumeMeasure (I := I) (M := M) g₀) :=
        fun k => (hK_t P hPball k).1
      have hint : MeasureTheory.Integrable
          (fun x => fr ^ 2 * CA l * ∑ k ∈ Finset.range (l + 2),
            (∑ n ∈ Finset.range (k + 1), ∑ e ∈ Finset.Nat.antidiagonalTuple n k,
              ∏ m : Fin n, riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
                ((iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x)))
          (riemannianVolumeMeasure (I := I) (M := M) g₀) :=
        (MeasureTheory.integrable_finsetSum _ (fun k _ => hint_k k)).const_mul _
      have hkey := normSq_le_integral_of_pointwise_fiberNormSq_le_rs (I := I) (M := M) g₀ 3 (4 + l)
        (iteratedCovGrad (I := I) g₀ 3 4 l (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁))
        _ hint (fun x => hcore_pt l x)
      refine le_trans hkey ?_
      rw [MeasureTheory.integral_const_mul,
        MeasureTheory.integral_finsetSum _ (fun k _ => hint_k k)]
      have hsum : (∑ k ∈ Finset.range (l + 2),
            ∫ x, ∑ n ∈ Finset.range (k + 1), ∑ e ∈ Finset.Nat.antidiagonalTuple n k,
              ∏ m : Fin n, riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
                ((iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x)
              ∂(riemannianVolumeMeasure (I := I) (M := M) g₀)) ≤
          (∑ k ∈ Finset.range (l + 2), K_t k) *
            (1 + ∑ j ∈ Finset.range (l + 2),
              ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum (fun k hk => ?_)
        refine le_trans (hK_t P hPball k).2 ?_
        refine mul_le_mul_of_nonneg_left ?_ (hK_t_nn k)
        have hmono : (∑ j ∈ Finset.range (k + 1),
              ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) ≤
            ∑ j ∈ Finset.range (l + 2), ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2 := by
          refine Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.range_mono ?_) (fun j _ _ => sq_nonneg _)
          rw [Finset.mem_range] at hk
          omega
        linarith
      calc fr ^ 2 * CA l * (∑ k ∈ Finset.range (l + 2),
              ∫ x, ∑ n ∈ Finset.range (k + 1), ∑ e ∈ Finset.Nat.antidiagonalTuple n k,
                ∏ m : Fin n, riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
                  ((iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x)
                ∂(riemannianVolumeMeasure (I := I) (M := M) g₀))
          ≤ fr ^ 2 * CA l * ((∑ k ∈ Finset.range (l + 2), K_t k) *
              (1 + ∑ j ∈ Finset.range (l + 2),
                ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left hsum (mul_nonneg hfr2_nn (hCA_nn l))
        _ = fr ^ 2 * CA l * (∑ k ∈ Finset.range (l + 2), K_t k) *
              (1 + ∑ j ∈ Finset.range (l + 2),
                ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) := by ring
  · have hem : IsEmpty M := not_nonempty_iff.mp hMne
    refine ⟨fun x => (hem.false x).elim, ?_⟩
    intro l
    have hz : ‖iteratedCovGrad (I := I) g₀ 3 4 l
        (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)‖ = 0 := by
      rw [SmoothCcTensor.norm_def, tensorL2Norm_def, tensorL2Inner,
        MeasureTheory.integral_of_isEmpty, Real.sqrt_zero]
    have hK_nn : 0 ≤ fr ^ 2 * CA l * (∑ k ∈ Finset.range (l + 2), K_t k) :=
      mul_nonneg (mul_nonneg hfr2_nn (hCA_nn l)) (Finset.sum_nonneg (fun k _ => hK_t_nn k))
    calc ‖iteratedCovGrad (I := I) g₀ 3 4 l
            (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)‖ ^ 2
        = 0 := by rw [hz]; norm_num
      _ ≤ fr ^ 2 * CA l * (∑ k ∈ Finset.range (l + 2), K_t k) *
            (1 + ∑ j ∈ Finset.range (l + 2),
              ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) :=
          mul_nonneg hK_nn (by linarith [hwin2_nn l])

theorem linearizedRicciConnectionDifferenceOrder1KernelField_order0sup_perOrder_l2_tameEnvelope
    (g₀ : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ (Λ : ℝ) (K : ℕ → ℝ), 0 ≤ Λ ∧ (∀ l, 0 ≤ K l) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀)
        (_hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P) δ)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w),
        (∀ j : ℕ, j ≤ a + 2 → ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ≤ R) →
        (∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ 3 4 x
            ((linearizedRicciConnectionDifferenceOrder1KernelField (I := I) g₀ g₁).toSection x) ≤ Λ ^ 2) ∧
        ∀ (l : ℕ),
          ‖iteratedCovGrad (I := I) g₀ 3 4 l
              (linearizedRicciConnectionDifferenceOrder1KernelField (I := I) g₀ g₁)‖ ^ 2 ≤
            K l * (1 + ∑ j ∈ Finset.range (l + 2),
              ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) := by
  classical
  obtain ⟨Λc, Kc, hΛc, hKc_nn, hcfeed⟩ :=
    connectionDifferenceContravariantInsertionField_order0sup_perOrder_l2_tameEnvelope
      (I := I) (M := M) g₀ a ha_super hR hδ₀
  refine ⟨5 * Λc, fun l => 25 * Kc l, mul_nonneg (by norm_num) hΛc,
    fun l => mul_nonneg (by norm_num) (hKc_nn l), ?_⟩
  intro g₁ P δ hδ_le hδ htie hPball
  obtain ⟨hcsup, hctame⟩ := hcfeed g₁ P hδ_le hδ htie hPball
  rw [linearizedRicciConnectionDifferenceOrder1KernelField]
  refine ⟨?_, ?_⟩
  · intro x
    have h := riemannianFiberNormSq_iteratedCovGrad_ricciOrderOneKernel_le g₀
      (connectionDifferenceContravariantInsertionField g₀ g₁) 0 x
    simp only [iteratedCovGrad_zero] at h
    exact h.trans ((mul_le_mul_of_nonneg_left (hcsup x) (by norm_num : (0 : ℝ) ≤ 25)).trans_eq
      (by ring))
  · intro l
    refine (norm_sq_iteratedCovGrad_ricciOrderOneKernel_le g₀ _ l).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hctame l) (by norm_num)

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry

end
