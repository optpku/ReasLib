/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Integration.L2.Tensor.FiberNormBounds
import ReasLib.Geometry.DifferentialGeometry.Analysis.Integration.L2.Tensor.FiberNormIdentity
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.TensorHilbert.RicciDeTurck.Remainder.Coefficient.PerOrderEnvelopes
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.PrincipalCometric.Extraction
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Jet.Bounds.IteratedCovariantDerivative

open DifferentialGeometry.TensorMetric
  (riemannianFiberNormSq riemannianFiberNormSq_eq_tensorInnerPointwise riemannianFiberNormSq_nonneg)
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature

noncomputable section

open MeasureTheory Set Filter Topology Bundle Manifold DifferentialGeometry.Tensor0SBundle
    ContinuousLinearMap
open MeasureTheory Set Filter Topology Bundle Manifold DifferentialGeometry.Tensor0SBundle
  ContinuousLinearMap
open scoped ENNReal NNReal BigOperators Manifold ContDiff

namespace DifferentialGeometry.Analysis.Sobolev

open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Analysis.Sobolev
    DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Sobolev.IntrinsicSobolev
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
  (deTurckPrincipalCometricCoeff)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance tensorRSRiemannianNormedAddCommGroup_local
    (r s : ℕ) [h : Bundle.RiemannianBundle (fun b : M ↦ Tensor0SBundle.TensorRSSpace r s I b)]
    (b : M) : NormedAddCommGroup (Tensor0SBundle.TensorRSSpace r s I b) :=
  (h.g.toCore b).toNormedAddCommGroupOfTopology
    (h.g.continuousAt b) (h.g.isVonNBounded b)

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] in
theorem operatorFieldCompose_l2_le_of_pointwise_fiberNormSq_bound_left
    (g : SmoothRiemannianMetric I M) (a b c : ℕ)
    (Φ : SmoothCcTensor g b c) (W : SmoothCcTensor g a b) (B : ℝ) (hB : 0 ≤ B)
    (hΦ : ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g b c x (Φ.toSection x) ≤ B ^ 2) :
    ‖ccOperatorFieldComp (I := I) (M := M) g a b c Φ W‖ ≤ B * ‖W‖ := by
  classical
  set F : M → ℝ := fun x => B ^ 2 *
    riemannianFiberNormSq (I := I) (M := M) g a b x (W.toSection x) with hF_def
  have hF_int : MeasureTheory.Integrable F
      (riemannianVolumeMeasure (I := I) (M := M) g) := by
    rw [hF_def]
    exact (integrable_riemannianFiberNormSq_toSection (I := I) (M := M) g a b W).const_mul _
  have hpt : ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g a c x
          ((ccOperatorFieldComp (I := I) (M := M) g a b c Φ W).toSection x) ≤ F x := by
    intro x
    rw [operatorFieldComposition_toSection]
    refine le_trans (riemannianFiberNormSq_compRS_le_mul (I := I) (M := M) g a b c x
      (Φ.toSection x) (W.toSection x)) ?_
    rw [hF_def]
    exact mul_le_mul_of_nonneg_right (hΦ x)
      (riemannianFiberNormSq_nonneg (I := I) (M := M) g a b x _)
  have hsq : ‖ccOperatorFieldComp (I := I) (M := M) g a b c Φ W‖ ^ 2 ≤ B ^ 2 * ‖W‖ ^ 2 := by
    have h1 := normSq_le_integral_of_pointwise_fiberNormSq_le_rs (I := I) (M := M) g a c
      (ccOperatorFieldComp (I := I) (M := M) g a b c Φ W) F hF_int hpt
    rw [hF_def, MeasureTheory.integral_const_mul] at h1
    have hbridge := tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs
      (I := I) (M := M) g a b W
    rw [← hbridge, ← SmoothCcTensor.norm_def (I := I) (M := M)] at h1
    exact h1
  have hrhs_nn : 0 ≤ B * ‖W‖ := mul_nonneg hB (norm_nonneg _)
  refine le_of_sq_le_sq ?_ hrhs_nn
  rw [mul_pow]
  exact hsq

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] in
theorem operatorFieldCompose_l2_le_of_pointwise_fiberNormSq_bound_right
    (g : SmoothRiemannianMetric I M) (a b c : ℕ)
    (Φ : SmoothCcTensor g b c) (W : SmoothCcTensor g a b) (B : ℝ) (hB : 0 ≤ B)
    (hW : ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g a b x (W.toSection x) ≤ B ^ 2) :
    ‖ccOperatorFieldComp (I := I) (M := M) g a b c Φ W‖ ≤ ‖Φ‖ * B := by
  classical
  set F : M → ℝ := fun x => B ^ 2 *
    riemannianFiberNormSq (I := I) (M := M) g b c x (Φ.toSection x) with hF_def
  have hF_int : MeasureTheory.Integrable F
      (riemannianVolumeMeasure (I := I) (M := M) g) := by
    rw [hF_def]
    exact (integrable_riemannianFiberNormSq_toSection (I := I) (M := M) g b c Φ).const_mul _
  have hpt : ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g a c x
          ((ccOperatorFieldComp (I := I) (M := M) g a b c Φ W).toSection x) ≤ F x := by
    intro x
    rw [operatorFieldComposition_toSection]
    refine le_trans (riemannianFiberNormSq_compRS_le_mul (I := I) (M := M) g a b c x
      (Φ.toSection x) (W.toSection x)) ?_
    rw [hF_def]
    calc riemannianFiberNormSq (I := I) (M := M) g b c x (Φ.toSection x) *
            riemannianFiberNormSq (I := I) (M := M) g a b x (W.toSection x)
        ≤ riemannianFiberNormSq (I := I) (M := M) g b c x (Φ.toSection x) * B ^ 2 :=
          mul_le_mul_of_nonneg_left (hW x)
            (riemannianFiberNormSq_nonneg (I := I) (M := M) g b c x _)
      _ = B ^ 2 * riemannianFiberNormSq (I := I) (M := M) g b c x (Φ.toSection x) := by ring
  have hsq : ‖ccOperatorFieldComp (I := I) (M := M) g a b c Φ W‖ ^ 2 ≤ ‖Φ‖ ^ 2 * B ^ 2 := by
    have h1 := normSq_le_integral_of_pointwise_fiberNormSq_le_rs (I := I) (M := M) g a c
      (ccOperatorFieldComp (I := I) (M := M) g a b c Φ W) F hF_int hpt
    rw [hF_def, MeasureTheory.integral_const_mul] at h1
    have hbridge := tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs
      (I := I) (M := M) g b c Φ
    rw [← hbridge, ← SmoothCcTensor.norm_def (I := I) (M := M)] at h1
    nlinarith [h1]
  have hrhs_nn : 0 ≤ ‖Φ‖ * B := mul_nonneg (norm_nonneg _) hB
  refine le_of_sq_le_sq ?_ hrhs_nn
  rw [mul_pow]
  exact hsq

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] in
theorem operatorFieldApply_l2_le_of_pointwise_fiberNormSq_bound_left
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (Φ : SmoothCcTensor g r s) (W : SmoothCcTensor g 0 r) (B : ℝ) (hB : 0 ≤ B)
    (hΦ : ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g r s x (Φ.toSection x) ≤ B ^ 2) :
    ‖operatorFieldApply (I := I) (M := M) g r s Φ W‖ ≤ B * ‖W‖ := by
  rw [← operatorFieldComposition_zero_eq_operatorFieldApply (I := I) (M := M) g r s Φ W]
  exact operatorFieldCompose_l2_le_of_pointwise_fiberNormSq_bound_left (I := I) (M := M) g 0 r s Φ W
    B hB hΦ

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] in
theorem operatorFieldApply_l2_le_of_pointwise_fiberNormSq_bound_right
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (Φ : SmoothCcTensor g r s) (W : SmoothCcTensor g 0 r) (B : ℝ) (hB : 0 ≤ B)
    (hW : ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g 0 r x (W.toSection x) ≤ B ^ 2) :
    ‖operatorFieldApply (I := I) (M := M) g r s Φ W‖ ≤ ‖Φ‖ * B := by
  rw [← operatorFieldComposition_zero_eq_operatorFieldApply (I := I) (M := M) g r s Φ W]
  exact operatorFieldCompose_l2_le_of_pointwise_fiberNormSq_bound_right (I := I) (M := M) g 0 r s Φ
    W B hB hW

theorem exists_iteratedCovGrad_fiberNormSq_le_ccTensorToHs_sq
    (g : SmoothRiemannianMetric I M) (s q m : ℕ)
    (h_super : 2 * (2 * (Module.finrank ℝ E / 2 + 1) + q) ≤ m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (T : SmoothCcTensor g 0 s) (x : M),
      riemannianFiberNormSq g 0 (s + q) x ((iteratedCovGrad g 0 s q T).toSection x) ≤
        C ^ 2 * ‖ccTensorToHs g s (m : ℝ) T‖ ^ 2 := by
  obtain ⟨A, hA, h⟩ := exists_iteratedCovGrad_fiberNormSq_le_l2Jet_sum g 0 s q m h_super
  obtain ⟨B, hB, hspec⟩ := hsJet_le g s m
  refine ⟨A * B, mul_nonneg hA hB, fun T x => (h T x).trans ?_⟩
  rw [← mul_pow, mul_assoc]
  exact pow_le_pow_left₀ (mul_nonneg hA (Finset.sum_nonneg fun _ _ => norm_nonneg _))
    (mul_le_mul_of_nonneg_left (hspec T) hA) 2

/-- A spectral Sobolev ball controls every lower covariant derivative with one radius. -/
theorem exists_iteratedCovGrad_le_of_ccTensorToHs_le
    (g : SmoothRiemannianMetric I M) (s m : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (T : SmoothCcTensor g 0 s),
      ‖ccTensorToHs g s (m : ℝ) T‖ ≤ R →
        ∀ j ≤ m, ‖iteratedCovGrad g 0 s j T‖ ≤ B := by
  obtain ⟨C, hC, h⟩ := hsJet_le g s m
  refine ⟨C * R, mul_nonneg hC hR, fun T hT j hj => ?_⟩
  exact (Finset.single_le_sum (f := fun k => ‖iteratedCovGrad g 0 s k T‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))).trans
    ((h T).trans (mul_le_mul_of_nonneg_left hT hC))

theorem deTurckPrincipalCometricCoeff_perOrder_l2_jet_tame
    (g₀ : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R₀ : ℝ} (hR₀ : 0 ≤ R₀)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ K : ℕ → ℝ, (∀ i, 0 ≤ K i) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀)
        (_hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P) δ)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w),
        (∀ j : ℕ, j ≤ a + 2 → ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ≤ R₀) →
        ∀ (i : ℕ),
          ‖iteratedCovGrad (I := I) g₀ 4 2 i
            (deTurckPrincipalCometricCoeff g₀ g₁)‖ ^ 2 ≤
            K i * (1 + ‖iteratedCovGrad g₀ 0 2 i P‖ ^ 2) := by
  obtain ⟨F, hF, hslot⟩ :=
    inverseMetricDifferenceSlotCoefficient_perOrder_l2_tame g₀ a ha_super hR₀ hδ₀
  refine ⟨fun i => (Module.finrank ℝ E : ℝ) ^ 3 * F i,
    fun i => mul_nonneg (by positivity) (hF i), ?_⟩
  intro g₁ P δ hδ_le hδ htie hP i
  rw [mul_assoc]
  exact (norm_sq_iteratedCovGrad_pureTrace_sub_le g₀ g₁ 2 i).trans
    (mul_le_mul_of_nonneg_left (hslot g₁ P hδ_le hδ htie hP i) (by positivity))

theorem deTurckPrincipalCometricCoeff_perOrder_l2_tame
    (g₀ : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R₀ : ℝ} (hR₀ : 0 ≤ R₀)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ K : ℕ → ℝ, (∀ i, 0 ≤ K i) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀)
        (_hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P) δ)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w),
        (∀ j : ℕ, j ≤ a + 2 → ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ≤ R₀) →
        ∀ (i : ℕ),
          ‖iteratedCovGrad (I := I) g₀ 4 2 i
              (deTurckPrincipalCometricCoeff (I := I) (M := M) g₀ g₁)‖ ≤
            K i * (1 + ‖ccTensorToHs (I := I) (M := M) g₀ 2 (i : ℝ) P‖) := by
  obtain ⟨K, hK, h⟩ := deTurckPrincipalCometricCoeff_perOrder_l2_jet_tame g₀ a ha_super hR₀ hδ₀
  choose C hC hjet using (fun i => hsJet_le g₀ 2 i)
  refine ⟨fun i => Real.sqrt (K i) * (1 + C i),
    fun i => mul_nonneg (Real.sqrt_nonneg _) (add_nonneg zero_le_one (hC i)), ?_⟩
  intro g₁ P δ hδ_le hδ htie hP i
  have hk := Real.sqrt_le_sqrt (h g₁ P hδ_le hδ htie hP i)
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (hK i)] at hk
  refine hk.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.mpr ⟨by have := hC i; positivity, ?_⟩)
    (Real.sqrt_nonneg _)
  have hs := Finset.single_le_sum (f := fun j => ‖iteratedCovGrad g₀ 0 2 j P‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_self i))
  refine (add_le_add le_rfl (pow_le_pow_left₀ (norm_nonneg _) (hs.trans (hjet i P)) 2)).trans ?_
  let H := ‖ccTensorToHs g₀ 2 (i : ℝ) P‖
  have hH : 0 ≤ H := norm_nonneg _
  calc 1 + (C i * H) ^ 2
    _ ≤ (1 + C i * H) ^ 2 := by nlinarith only [mul_nonneg (hC i) hH]
    _ ≤ ((1 + C i) * (1 + H)) ^ 2 :=
      pow_le_pow_left₀ (add_nonneg zero_le_one (mul_nonneg (hC i) hH))
        (by nlinarith only [hC i, hH]) 2

omit [NeZero (Module.finrank ℝ E)] in
theorem operatorFieldApplication_jet_l2Sq_le
    (g : SmoothRiemannianMetric I M) (b c j : ℕ)
    (Φ : SmoothCcTensor g b c) (W : SmoothCcTensor g 0 b) (K : ℕ → ℝ)
    (hK : ∀ i, i ≤ j → 0 ≤ K i)
    (hΦ : ∀ i, i ≤ j → ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g b (c + i) x
          ((iteratedCovGrad (I := I) g b c i Φ).toSection x) ≤ K i) :
    ‖iteratedCovGrad (I := I) g 0 c j
        (operatorFieldApply (I := I) (M := M) g b c Φ W)‖ ^ 2 ≤
      diagonalGridGrowthFactor (E := E) j *
        ∑ i ∈ Finset.range (j + 1), K i *
          ∑ l ∈ Finset.range (j + 1 - i),
            ‖iteratedCovGrad (I := I) g 0 b l W‖ ^ 2 := by
  classical
  let μ := riemannianVolumeMeasure (I := I) (M := M) g
  set F : M → ℝ := fun x => diagonalGridGrowthFactor (E := E) j *
    ∑ i ∈ Finset.range (j + 1), K i *
      ∑ l ∈ Finset.range (j + 1 - i),
        riemannianFiberNormSq (I := I) (M := M) g 0 (b + l) x
          ((iteratedCovGrad (I := I) g 0 b l W).toSection x) with hF_def
  have hF_int : MeasureTheory.Integrable F μ := by
    rw [hF_def]
    exact (MeasureTheory.integrable_finsetSum (Finset.range (j + 1)) (fun i _ =>
      (MeasureTheory.integrable_finsetSum (Finset.range (j + 1 - i)) (fun l _ =>
        integrable_riemannianFiberNormSq_toSection (I := I) (M := M) g 0 (b + l)
          (iteratedCovGrad (I := I) g 0 b l W))).const_mul (K i))).const_mul _
  have hpt : ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g 0 (c + j) x
          ((iteratedCovGrad (I := I) g 0 c j
            (operatorFieldApply (I := I) (M := M) g b c Φ W)).toSection x) ≤ F x := by
    intro x
    refine le_trans
      (riemannianFiberNormSq_iteratedCovGrad_comp_diagonalProductGrid_le g j 0 b c Φ W x) ?_
    rw [hF_def]
    refine mul_le_mul_of_nonneg_left ?_ (diagonalGridGrowthFactor_nonneg (E := E) j)
    refine Finset.sum_le_sum (fun i hi => ?_)
    have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    exact mul_le_mul (hΦ i hij x) le_rfl
      (Finset.sum_nonneg (fun l _ =>
        riemannianFiberNormSq_nonneg (I := I) (M := M) g 0 (b + l) x _)) (hK i hij)
  have hnorm := normSq_le_integral_of_pointwise_fiberNormSq_le_rs
    (I := I) (M := M) g 0 (c + j)
    (iteratedCovGrad (I := I) g 0 c j
      (operatorFieldApply (I := I) (M := M) g b c Φ W)) F hF_int hpt
  refine le_trans hnorm (le_of_eq ?_)
  rw [hF_def, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_finsetSum (Finset.range (j + 1)) (fun i _ =>
      (MeasureTheory.integrable_finsetSum (Finset.range (j + 1 - i)) (fun l _ =>
        integrable_riemannianFiberNormSq_toSection (I := I) (M := M) g 0 (b + l)
          (iteratedCovGrad (I := I) g 0 b l W))).const_mul (K i))]
  apply congrArg (fun z : ℝ => diagonalGridGrowthFactor (E := E) j * z)
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [MeasureTheory.integral_const_mul,
    MeasureTheory.integral_finsetSum (Finset.range (j + 1 - i)) (fun l _ =>
      integrable_riemannianFiberNormSq_toSection (I := I) (M := M) g 0 (b + l)
        (iteratedCovGrad (I := I) g 0 b l W))]
  apply congrArg (fun z : ℝ => K i * z)
  exact Finset.sum_congr rfl (fun l _ => by
    rw [SmoothCcTensor.norm_def,
      tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs
        (I := I) (M := M) g 0 (b + l)])

end DifferentialGeometry.Analysis.Sobolev

end
