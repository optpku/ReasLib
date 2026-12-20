/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Coefficients.ConnectionInsertionFirstOrderBounds

open DifferentialGeometry.TensorMetric
  (riemannianFiberNormSq riemannianFiberNormSq_nonneg)
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold MeasureTheory Set DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry.PDE.RicciFlow

open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure

open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert
open DifferentialGeometry.Analysis.Spectral.DeTurckCoefficients
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.PDE.DeTurck.RicciLinearization
open LieCorrectionZeroFiberOperators

variable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
    [BoundarylessManifold I M] in
private theorem reindexCoefficientInputSlots_refl_local (g : SmoothRiemannianMetric I M)
    (r s : ℕ) (R : SmoothCcTensor g r s) :
    reindexCoefficientInputSlots (I := I) (M := M) g r s R (Equiv.refl _) = R := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  apply ContinuousLinearMap.ext
  intro D
  rw [reindexCoefficientInputSlots_toSection, reindexCoefficientInputSlotsFiber_apply]
  congr 1

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
theorem covariantJetGrid_h1_tame_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) {r s : ℕ} (C : ℕ → ℝ)
    (hC : ∀ i, 0 ≤ C i) :
    ∃ B0 B1 : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B0 R) ∧
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B1 R) ∧
      ∀ (P : SmoothCcTensor g 0 2) (Φ : SmoothCcTensor g r s)
        (R A : ℝ), 0 ≤ R → 0 ≤ A →
        (∑ j ∈ Finset.range 3,
          ‖iteratedCovGrad (I := I) g 0 2 j P‖ ^ 2) ≤ R ^ 2 →
        ‖iteratedCovGrad (I := I) g 0 2 3 P‖ ≤ A →
        (∀ (i : ℕ), i < 2 → ∀ x : M,
          riemannianFiberNormSq (I := I) (M := M) g r (s + i) x
              ((iteratedCovGrad (I := I) g r s i Φ).toSection x) ≤
            C i * ∑ k ∈ Finset.range (i + 3),
              lowJetGrid (I := I) (M := M) g P k x) →
        (∑ i ∈ Finset.range 2,
          ‖iteratedCovGrad (I := I) g r s i Φ‖ ^ 2) ≤
          (B0 R + B1 R * A) ^ 2 := by
  classical
  obtain ⟨K0, hK0, hgrid0⟩ := h2_grid_int (I := I) (M := M) hDim g
  obtain ⟨K3, hK3, hgrid3⟩ := h3_top_grid_int (I := I) (M := M) hDim g
  let L : ℝ → ℕ → ℝ := fun R i ↦
    ∑ k ∈ Finset.range (i + 3), if k = 3 then 0 else K0 R k
  let T : ℝ → ℕ → ℝ := fun R i ↦
    ∑ k ∈ Finset.range (i + 3), if k = 3 then K3 R else 0
  let Q0 : ℝ → ℝ := fun R ↦
    ∑ i ∈ Finset.range 2, C i * L R i
  let Q1 : ℝ → ℝ := fun R ↦
    ∑ i ∈ Finset.range 2, C i * T R i
  let B0 : ℝ → ℝ := fun R ↦ Real.sqrt (Q0 R)
  let B1 : ℝ → ℝ := fun R ↦ Real.sqrt (Q1 R)
  have hL : ∀ R : ℝ, 0 ≤ R → ∀ i, 0 ≤ L R i := by
    intro R hR i
    exact Finset.sum_nonneg fun k _ ↦ by
      by_cases hk : k = 3
      · simp [hk]
      · simp only [ite_eq_right hk]
        exact hK0 R hR k
  have hT : ∀ R : ℝ, 0 ≤ R → ∀ i, 0 ≤ T R i := by
    intro R hR i
    exact Finset.sum_nonneg fun k _ ↦ by
      by_cases hk : k = 3
      · simp only [hk, ite_eq_left]
        exact hK3 R hR
      · simp [hk]
  have hQ0 : ∀ R : ℝ, 0 ≤ R → 0 ≤ Q0 R := by
    intro R hR
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hC i) (hL R hR i)
  have hQ1 : ∀ R : ℝ, 0 ≤ R → 0 ≤ Q1 R := by
    intro R hR
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hC i) (hT R hR i)
  refine ⟨B0, B1, fun R _ ↦ Real.sqrt_nonneg _,
    fun R _ ↦ Real.sqrt_nonneg _, ?_⟩
  intro P Φ R A hR hA hP2 htop hΦ
  let Km : ℕ → ℝ := fun k ↦ if k = 3 then K3 R * A ^ 2 else K0 R k
  have hKm : ∀ k, 0 ≤ Km k := by
    intro k
    by_cases hk : k = 3
    · simp only [Km, hk, ite_eq_left]
      exact mul_nonneg (hK3 R hR) (sq_nonneg A)
    · simp only [Km, ite_eq_right hk]
      exact hK0 R hR k
  have hgr : ∀ k : ℕ, k ≤ 3 →
      MeasureTheory.Integrable (lowJetGrid (I := I) (M := M) g P k)
        (riemannianVolumeMeasure (I := I) (M := M) g) ∧
      (∫ x, lowJetGrid (I := I) (M := M) g P k x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g)) ≤ Km k := by
    intro k hk
    have hlow : lowJetGrid (I := I) (M := M) g P k = fun x =>
        ∑ n ∈ Finset.range (k + 1),
          ∑ e ∈ Finset.Nat.antidiagonalTuple n k,
            ∏ m, riemannianFiberNormSq (I := I) (M := M) g 0 (2 + e m) x
              ((iteratedCovGrad (I := I) g 0 2 (e m) P).toSection x) := by
      rfl
    rw [hlow]
    by_cases hk3 : k = 3
    · subst k
      simpa only [Km, ite_eq_left, Nat.reduceAdd] using
        hgrid3 P R A hR hA hP2 htop
    · have hk2 : k ≤ 2 := by omega
      simpa only [Km, ite_eq_right hk3] using
        hgrid0 P R hR hP2 k hk2
  have hle := grid_h1_le (I := I) (M := M) g P Km C
    hgr hC Φ hΦ
  have hsplit : ∀ i : ℕ,
      (∑ k ∈ Finset.range (i + 3), Km k) = L R i + T R i * A ^ 2 := by
    intro i
    simp only [L, T]
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : k = 3
    · simp only [Km, hk, ite_eq_left]
      ring
    · simp only [Km, ite_eq_right hk]
      ring
  have hQeq :
      (∑ i ∈ Finset.range 2,
        C i * ∑ k ∈ Finset.range (i + 3), Km k) =
        Q0 R + Q1 R * A ^ 2 := by
    calc
      _ = ∑ i ∈ Finset.range 2,
          (C i * L R i + (C i * T R i) * A ^ 2) := by
            apply Finset.sum_congr rfl
            intro i _
            rw [hsplit i]
            ring
      _ = (∑ i ∈ Finset.range 2, C i * L R i) +
          ∑ i ∈ Finset.range 2, (C i * T R i) * A ^ 2 := by
            rw [Finset.sum_add_distrib]
      _ = Q0 R + Q1 R * A ^ 2 := by
            simp only [Q0, Q1, Finset.sum_mul]
  rw [hQeq] at hle
  calc
    _ ≤ Q0 R + Q1 R * A ^ 2 := hle
    _ = (B0 R) ^ 2 + (B1 R * A) ^ 2 := by
      simp only [B0, B1, mul_pow, Real.sq_sqrt (hQ0 R hR),
        Real.sq_sqrt (hQ1 R hR)]
    _ ≤ (B0 R + B1 R * A) ^ 2 := by
      nlinarith [mul_nonneg (Real.sqrt_nonneg (Q0 R))
        (mul_nonneg (Real.sqrt_nonneg (Q1 R)) hA)]

private theorem app_h1h2
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) (p r c : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (Φ : SmoothCcTensor g r c) (W : SmoothCcTensor g p r) (A B : ℝ),
        0 ≤ A → 0 ≤ B →
        (∑ j ∈ Finset.range 2,
          ‖iteratedCovGrad (I := I) g r c j Φ‖ ^ 2) ≤ A ^ 2 →
        (∑ j ∈ Finset.range 3,
          ‖iteratedCovGrad (I := I) g p r j W‖ ^ 2) ≤ B ^ 2 →
        (∑ j ∈ Finset.range 2,
          ‖iteratedCovGrad (I := I) g p c j
            (ccOperatorFieldComp (I := I) (M := M) g p r c Φ W)‖ ^ 2) ≤
          (C * A * B) ^ 2 := by
  obtain ⟨C, hC, happ⟩ := operator_field_composition_h1_h2_to_h1_bound (I := I) (M := M) hDim g p r c
  refine ⟨C, hC, ?_⟩
  intro Φ W A B hA hB hΦ hW
  have hnorm := happ Φ W A B hA hB hΦ hW
  have hsquare := pow_le_pow_left₀
    (norm_nonneg (⟨ccOperatorFieldComp (I := I) (M := M) g p r c Φ W⟩ :
      SmoothCcTensorH1 g p c)) hnorm 2
  rw [smooth_cc_tensor_h1_norm_sq_eq_covariant_jet (I := I) (M := M) g p c
    (ccOperatorFieldComp (I := I) (M := M) g p r c Φ W)] at hsquare
  have hsum : (∑ j ∈ Finset.range 2,
      ‖iteratedCovGrad (I := I) g p c j
        (ccOperatorFieldComp (I := I) (M := M) g p r c Φ W)‖ ^ 2) =
      ‖ccOperatorFieldComp (I := I) (M := M) g p r c Φ W‖ ^ 2 +
        ‖covGrad (I := I) g p c
          (ccOperatorFieldComp (I := I) (M := M) g p r c Φ W)‖ ^ 2 := by
    norm_num [Finset.sum_range_succ, iteratedCovGrad_zero, iteratedCovGrad_succ]
    simp only [Nat.add_zero]
  rw [hsum]
  exact hsquare

private theorem app_h2h1
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) (p r c : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (Φ : SmoothCcTensor g r c) (W : SmoothCcTensor g p r) (A B : ℝ),
        0 ≤ A → 0 ≤ B →
        (∑ j ∈ Finset.range 3,
          ‖iteratedCovGrad (I := I) g r c j Φ‖ ^ 2) ≤ A ^ 2 →
        (∑ j ∈ Finset.range 2,
          ‖iteratedCovGrad (I := I) g p r j W‖ ^ 2) ≤ B ^ 2 →
        (∑ j ∈ Finset.range 2,
          ‖iteratedCovGrad (I := I) g p c j
            (ccOperatorFieldComp (I := I) (M := M) g p r c Φ W)‖ ^ 2) ≤
          (C * A * B) ^ 2 := by
  obtain ⟨C, hC, happ⟩ := operator_field_composition_h2_h1_to_h1_bound (I := I) (M := M) hDim g p r c
  refine ⟨C, hC, ?_⟩
  intro Φ W A B hA hB hΦ hW
  have hnorm := happ Φ W A B hA hB hΦ hW
  have hsquare := pow_le_pow_left₀
    (norm_nonneg (⟨ccOperatorFieldComp (I := I) (M := M) g p r c Φ W⟩ :
      SmoothCcTensorH1 g p c)) hnorm 2
  rw [smooth_cc_tensor_h1_norm_sq_eq_covariant_jet (I := I) (M := M) g p c
    (ccOperatorFieldComp (I := I) (M := M) g p r c Φ W)] at hsquare
  have hsum : (∑ j ∈ Finset.range 2,
      ‖iteratedCovGrad (I := I) g p c j
        (ccOperatorFieldComp (I := I) (M := M) g p r c Φ W)‖ ^ 2) =
      ‖ccOperatorFieldComp (I := I) (M := M) g p r c Φ W‖ ^ 2 +
        ‖covGrad (I := I) g p c
          (ccOperatorFieldComp (I := I) (M := M) g p r c Φ W)‖ ^ 2 := by
    norm_num [Finset.sum_range_succ, iteratedCovGrad_zero, iteratedCovGrad_succ]
    simp only [Nat.add_zero]
  rw [hsum]
  exact hsquare

theorem linearizedRicciConnectionDifferenceOrder0CoeffField_h1_tame_bound
    (hDim : Module.finrank ℝ E = 3)
    (g₀ : SmoothRiemannianMetric I M) {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ B0 B1 : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B0 R) ∧
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B1 R) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w +
            ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ_nonneg : 0 ≤ δ)
        (_hbound : metricCauchySchwarzBound (I := I) (M := M) g₀
          (ccTensorBilinSymm (I := I) g₀ P) δ)
        (R A : ℝ), 0 ≤ R → 0 ≤ A →
        (∑ j ∈ Finset.range 3,
          ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) ≤ R ^ 2 →
        ‖iteratedCovGrad (I := I) g₀ 0 2 3 P‖ ≤ A →
        (∑ i ∈ Finset.range 2,
          ‖iteratedCovGrad (I := I) g₀ 2 2 i
            (linearizedRicciConnectionDifferenceOrder0CoeffField
              (I := I) (M := M) g₀ g₁)‖ ^ 2) ≤
          (B0 R + B1 R * A) ^ 2 := by
  obtain ⟨C, hC, hpt⟩ :=
    riemannianFiberNormSq_iteratedCovGrad_linearizedRicciConnectionDifferenceOrder0Coeff_diagGrid_le
      (I := I) (M := M) g₀ hδ₀
  obtain ⟨B0, B1, hB0, hB1, hgrid⟩ :=
    covariantJetGrid_h1_tame_bound (I := I) (M := M) (r := 2) (s := 2) hDim g₀ C hC
  refine ⟨B0, B1, hB0, hB1, ?_⟩
  intro g₁ P htie δ hδ_le hδ_nonneg hbound R A hR hA hP2 htop
  exact hgrid P
    (linearizedRicciConnectionDifferenceOrder0CoeffField (I := I) (M := M) g₀ g₁)
    R A hR hA hP2 htop
    (fun i hi x ↦ hpt g₁ P htie hδ_le hδ_nonneg hbound i x)

theorem exists_deTurckLieConnectionDifferenceDerivativeCoefficient_covariantJetNormSq_one_tame_bound
    (hDim : Module.finrank ℝ E = 3)
    (g₀ g_bg : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ B0 B1 : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B0 R) ∧
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B1 R) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w +
            ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ_nonneg : 0 ≤ δ)
        (_hbound : metricCauchySchwarzBound (I := I) (M := M) g₀
          (ccTensorBilinSymm (I := I) g₀ P) δ)
        (R A : ℝ), 0 ≤ R → 0 ≤ A →
        (∑ j ∈ Finset.range 3,
          ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) ≤ R ^ 2 →
        ‖iteratedCovGrad (I := I) g₀ 0 2 3 P‖ ≤ A →
        (∑ i ∈ Finset.range 2,
          ‖iteratedCovGrad (I := I) g₀ 2 2 i
            (deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g₀ g₁ g_bg)‖ ^ 2) ≤
          (B0 R + B1 R * A) ^ 2 := by
  obtain ⟨C, hC, hpt⟩ :=
    deTurckLieConnectionDifferenceDerivCoeffField_covariant_pointwise_bound
      (I := I) (M := M) g₀ g_bg hδ₀
  obtain ⟨B0, B1, hB0, hB1, hgrid⟩ :=
    covariantJetGrid_h1_tame_bound (I := I) (M := M) (r := 2) (s := 2) hDim g₀ C hC
  refine ⟨B0, B1, hB0, hB1, ?_⟩
  intro g₁ P htie δ hδ_le hδ_nonneg hbound R A hR hA hP2 htop
  exact hgrid P
    (deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g₀ g₁ g_bg)
    R A hR hA hP2 htop
    (fun i hi x ↦ hpt g₁ P htie hδ_le hδ_nonneg hbound i x)

theorem exists_deTurckLieCovariantDerivativeInsertion_backgroundDifference_covariantJetNormSq_one_tame_bound
    (hDim : Module.finrank ℝ E = 3)
    (g₀ g_bg : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ B0 B1 : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B0 R) ∧
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B1 R) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w +
            ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ_nonneg : 0 ≤ δ)
        (_hbound : metricCauchySchwarzBound (I := I) (M := M) g₀
          (ccTensorBilinSymm (I := I) g₀ P) δ)
        (R A : ℝ), 0 ≤ R → 0 ≤ A →
        (∑ j ∈ Finset.range 3,
          ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) ≤ R ^ 2 →
        ‖iteratedCovGrad (I := I) g₀ 0 2 3 P‖ ≤ A →
        (∑ i ∈ Finset.range 2,
          ‖iteratedCovGrad (I := I) g₀ 2 2 i
            (deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g₀ g₁ g_bg -
              deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g₀ g₁ g₀)‖ ^ 2) ≤
          (B0 R + B1 R * A) ^ 2 := by
  classical
  obtain ⟨C, hC, hpt⟩ :=
    palatiniEndoTermDiff_pointwise_gridWindow (I := I) (M := M) g₀ g_bg hδ₀
  obtain ⟨B0, B1, hB0, hB1, hgrid⟩ :=
    covariantJetGrid_h1_tame_bound (I := I) (M := M) (r := 2) (s := 2) hDim g₀ C hC
  refine ⟨B0, B1, hB0, hB1, ?_⟩
  intro g₁ P htie δ hδ_le hδ_nonneg hbound R A hR hA hP2 htop
  have hpt' : ∀ (i : ℕ), i < 2 → ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x
          ((iteratedCovGrad (I := I) g₀ 2 2 i
            (deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g₀ g₁ g_bg -
              deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g₀ g₁ g₀)).toSection x) ≤
        C i * ∑ k ∈ Finset.range (i + 3),
          lowJetGrid (I := I) (M := M) g₀ P k x := by
    intro i hi x
    let b : ℕ → ℝ := fun l' ↦
      riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l') x
        ((iteratedCovGrad (I := I) g₀ 0 2 l' P).toSection x)
    have hb : ∀ l', 0 ≤ b l' := fun l' ↦
      riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + l') x _
    have hwin := Combinatorics.antidiagonalTupleGridWindow_mono b hb
      (show i + 2 ≤ i + 3 by omega)
    have hwin' :
        Combinatorics.antidiagonalTupleGridWindow b (i + 2) ≤
          ∑ k ∈ Finset.range (i + 3),
            lowJetGrid (I := I) (M := M) g₀ P k x := by
      simpa only [b, Combinatorics.antidiagonalTupleGridWindow,
        Combinatorics.antidiagonalTupleGrid, lowJetGrid] using hwin
    exact (hpt g₁ P htie hδ_le hδ_nonneg hbound i x).trans
      (mul_le_mul_of_nonneg_left hwin' (hC i))
  exact hgrid P
    (deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g₀ g₁ g_bg -
      deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g₀ g₁ g₀)
    R A hR hA hP2 htop hpt'

theorem lieCorrectionZeroRiemann_h1_tame_bound
    (hDim : Module.finrank ℝ E = 3)
    (g₀ : SmoothRiemannianMetric I M) {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ B0 B1 : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B0 R) ∧
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B1 R) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w +
            ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ_nonneg : 0 ≤ δ)
        (_hbound : metricCauchySchwarzBound (I := I) (M := M) g₀
          (ccTensorBilinSymm (I := I) g₀ P) δ)
        (R A : ℝ), 0 ≤ R → 0 ≤ A →
        (∑ j ∈ Finset.range 3,
          ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) ≤ R ^ 2 →
        ‖iteratedCovGrad (I := I) g₀ 0 2 3 P‖ ≤ A →
        (∑ i ∈ Finset.range 2,
          ‖iteratedCovGrad (I := I) g₀ 2 2 i
            (lieCorrectionZeroRiemann (I := I) (M := M) g₀ g₁)‖ ^ 2) ≤
          (B0 R + B1 R * A) ^ 2 := by
  classical
  obtain ⟨Bt, hBt, htrace⟩ :=
    trace_h2 2 hDim g₀ hδ₀
  obtain ⟨Cp, hCp, happ⟩ :=
    operator_field_composition_h2_h2_to_h2_bound (I := I) (M := M) hDim g₀ 2 4 2
  let Fr : ℝ := ∑ j ∈ Finset.range 3,
    ‖iteratedCovGrad (I := I) g₀ 2 4 j
      (lieCorrectionZeroRiemRestField (I := I) (M := M) g₀)‖ ^ 2
  let Br : ℝ := Real.sqrt Fr
  let B0 : ℝ → ℝ := fun R ↦ Cp * Bt R * Br
  let B1 : ℝ → ℝ := fun _ ↦ 0
  have hFr : 0 ≤ Fr := Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  have hBr : 0 ≤ Br := Real.sqrt_nonneg _
  have hRf : (∑ j ∈ Finset.range 3,
      ‖iteratedCovGrad (I := I) g₀ 2 4 j
        (lieCorrectionZeroRiemRestField (I := I) (M := M) g₀)‖ ^ 2) ≤ Br ^ 2 := by
    rw [show Br ^ 2 = Fr by simp only [Br, Real.sq_sqrt hFr]]
  refine ⟨B0, B1, fun R hR ↦
    mul_nonneg (mul_nonneg hCp (hBt R hR)) hBr,
    fun R hR ↦ le_rfl, ?_⟩
  intro g₁ P htie δ hδ_le hδ_nonneg hbound R A hR hA hP2 htop
  have hTr : (∑ i ∈ Finset.range 3,
      ‖iteratedCovGrad (I := I) g₀ 4 2 i
        (reindexedPureTrace g₀ g₁ 2 lieCorrectionZeroRiemPerm2)‖ ^ 2) ≤
      (Bt R) ^ 2 :=
    htrace g₁ P htie hδ_le hδ_nonneg hbound
      lieCorrectionZeroRiemPerm2 R hR hP2
  have hApp := happ
    (reindexedPureTrace g₀ g₁ 2 lieCorrectionZeroRiemPerm2)
    (lieCorrectionZeroRiemRestField (I := I) (M := M) g₀)
    (Bt R) Br (hBt R hR) hBr hTr hRf
  have hAppJet : (∑ i ∈ Finset.range 2,
      ‖iteratedCovGrad (I := I) g₀ 2 2 i
        (ccOperatorFieldComp (I := I) (M := M) g₀ 2 4 2
          (reindexedPureTrace g₀ g₁ 2 lieCorrectionZeroRiemPerm2)
          (lieCorrectionZeroRiemRestField (I := I) (M := M) g₀))‖ ^ 2) ≤
      (B0 R) ^ 2 := by
    calc
      _ ≤ ∑ i ∈ Finset.range 3,
          ‖iteratedCovGrad (I := I) g₀ 2 2 i
            (ccOperatorFieldComp (I := I) (M := M) g₀ 2 4 2
              (reindexedPureTrace g₀ g₁ 2 lieCorrectionZeroRiemPerm2)
              (lieCorrectionZeroRiemRestField (I := I) (M := M) g₀))‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_subset_range.mpr (by omega))
          (fun i _ _ ↦ sq_nonneg _)
      _ ≤ (Cp * Bt R * Br) ^ 2 := hApp
      _ = (B0 R) ^ 2 := by rfl
  rw [lieCorrectionZeroRiemann_eq_field (I := I) (M := M) g₀ g₁]
  simpa only [lieCorrectionZeroRiemannField, B1, zero_mul, add_zero,
    DifferentialGeometry.Analysis.Spectral.iteratedCovGrad_smul,
    norm_smul, Real.norm_eq_abs,
    abs_neg, abs_one, one_mul] using hAppJet

theorem lieCorrectionZeroVectorBundle_h1_tame_bound
    (hDim : Module.finrank ℝ E = 3)
    (g₀ : SmoothRiemannianMetric I M) {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ B0 B1 : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B0 R) ∧
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B1 R) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w +
            ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ_nonneg : 0 ≤ δ)
        (_hbound : metricCauchySchwarzBound (I := I) (M := M) g₀
          (ccTensorBilinSymm (I := I) g₀ P) δ)
        (R A : ℝ), 0 ≤ R → 0 ≤ A →
        (∑ j ∈ Finset.range 3,
          ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) ≤ R ^ 2 →
        ‖iteratedCovGrad (I := I) g₀ 0 2 3 P‖ ≤ A →
        (∑ i ∈ Finset.range 2,
          ‖iteratedCovGrad (I := I) g₀ 2 2 i
            (lieCorrectionZeroVectorBundle (I := I) (M := M) g₀ g₁)‖ ^ 2) ≤
          (B0 R + B1 R * A) ^ 2 := by
  classical
  obtain ⟨Bt1, hBt1, htr1⟩ := trace_h2 (I := I) (M := M) 1 hDim g₀ hδ₀
  obtain ⟨Bt2, hBt2, htr2⟩ := trace_h2 (I := I) (M := M) 2 hDim g₀ hδ₀
  obtain ⟨Cv, hCv, hvprod⟩ := operator_field_composition_h2_h2_to_h2_bound
    (I := I) (M := M) hDim g₀ 0 3 1
  obtain ⟨Ci, hCi, hiprod⟩ := operator_field_composition_h2_h2_to_h2_bound
    (I := I) (M := M) hDim g₀ 2 3 1
  obtain ⟨Cn, hCn, hnprod⟩ := app_h1h2
    (I := I) (M := M) hDim g₀ 2 1 4
  obtain ⟨Co, hCo, hoprod⟩ := app_h2h1
    (I := I) (M := M) hDim g₀ 2 4 2
  let sf : ℕ → ℝ := fun w ↦ Real.sqrt ((Module.finrank ℝ E : ℝ) ^ w)
  let Vb : ℝ → ℝ → ℝ := fun R J ↦ Cv * Bt1 R * J
  let Ib : ℝ → ℝ → ℝ := fun R J ↦ Ci * Bt1 R * (sf 2 * Vb R J)
  let Nb : ℝ → ℝ → ℝ := fun R J ↦ Cn * (sf 1 * R) * Ib R J
  let Ob : ℝ → ℝ → ℝ := fun R J ↦ Co * Bt2 R * Nb R J
  let B0 : ℝ → ℝ := fun R ↦ 2 * Ob R R
  let B1 : ℝ → ℝ := fun R ↦ 2 * Ob R 1
  have hsf : ∀ w : ℕ, 0 ≤ sf w := fun w ↦ Real.sqrt_nonneg _
  have hVb : ∀ R : ℝ, 0 ≤ R → ∀ J : ℝ, 0 ≤ J → 0 ≤ Vb R J := by
    intro R hR J hJ
    exact mul_nonneg (mul_nonneg hCv (hBt1 R hR))
      hJ
  have hIb : ∀ R : ℝ, 0 ≤ R → ∀ J : ℝ, 0 ≤ J → 0 ≤ Ib R J := by
    intro R hR J hJ
    exact mul_nonneg (mul_nonneg hCi (hBt1 R hR))
      (mul_nonneg (hsf 2) (hVb R hR J hJ))
  have hNb : ∀ R : ℝ, 0 ≤ R → ∀ J : ℝ, 0 ≤ J → 0 ≤ Nb R J := by
    intro R hR J hJ
    exact mul_nonneg (mul_nonneg hCn
      (mul_nonneg (hsf 1) hR))
      (hIb R hR J hJ)
  have hOb : ∀ R : ℝ, 0 ≤ R → ∀ J : ℝ, 0 ≤ J → 0 ≤ Ob R J := by
    intro R hR J hJ
    exact mul_nonneg (mul_nonneg hCo (hBt2 R hR)) (hNb R hR J hJ)
  refine ⟨B0, B1, fun R hR ↦
      mul_nonneg (by norm_num) (hOb R hR R hR),
    fun R hR ↦ mul_nonneg (by norm_num) (hOb R hR 1 zero_le_one), ?_⟩
  intro g₁ P htie δ hδ_le hδ_nonneg hbound R A hR hA hP2 htop
  have hRA : 0 ≤ R + A := add_nonneg hR hA
  have htop2 : ‖iteratedCovGrad (I := I) g₀ 0 2 3 P‖ ^ 2 ≤ A ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htop 2
  have hP3 : (∑ j ∈ Finset.range 4,
      ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) ≤ (R + A) ^ 2 := by
    calc
      _ = (∑ j ∈ Finset.range 3,
          ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) +
          ‖iteratedCovGrad (I := I) g₀ 0 2 3 P‖ ^ 2 := by
            rw [show (4 : ℕ) = 3 + 1 by norm_num, Finset.sum_range_succ]
      _ ≤ R ^ 2 + A ^ 2 := add_le_add hP2 htop2
      _ ≤ (R + A) ^ 2 := by nlinarith [mul_nonneg hR hA]
  let T1 : SmoothCcTensor g₀ 3 1 :=
    reindexedPureTrace g₀ g₁ 1 (Equiv.refl _)
  let T1i : SmoothCcTensor g₀ 3 1 :=
    reindexedPureTrace g₀ g₁ 1 lieCorrectionZeroIVPerm
  let T2 : SmoothCcTensor g₀ 4 2 :=
    reindexedPureTrace g₀ g₁ 2 lieCorrectionZeroVectorBundleTracePermutation
  let K : SmoothCcTensor g₀ 0 3 :=
    metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g₀ g₁ g₀
  let Vf : SmoothCcTensor g₀ 0 1 :=
    ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 1 T1 K
  let Vs : SmoothCcTensor g₀ 2 3 :=
    slotExtendIter (I := I) (M := M) g₀ 0 1 2 Vf
  let Iv : SmoothCcTensor g₀ 2 1 :=
    ccOperatorFieldComp (I := I) (M := M) g₀ 2 3 1 T1i Vs
  let Ks : SmoothCcTensor g₀ 1 4 :=
    slotExtendIter (I := I) (M := M) g₀ 0 3 1 K
  let Inn : SmoothCcTensor g₀ 2 4 :=
    ccOperatorFieldComp (I := I) (M := M) g₀ 2 1 4 Ks Iv
  let Out : SmoothCcTensor g₀ 2 2 :=
    ccOperatorFieldComp (I := I) (M := M) g₀ 2 4 2 T2 Inn
  have hT1 : (∑ i ∈ Finset.range 3,
      ‖iteratedCovGrad (I := I) g₀ 3 1 i T1‖ ^ 2) ≤ (Bt1 R) ^ 2 := by
    simpa only [T1] using htr1 g₁ P htie hδ_le hδ_nonneg hbound
      (Equiv.refl _) R hR hP2
  have hT1i : (∑ i ∈ Finset.range 3,
      ‖iteratedCovGrad (I := I) g₀ 3 1 i T1i‖ ^ 2) ≤ (Bt1 R) ^ 2 := by
    simpa only [T1i] using htr1 g₁ P htie hδ_le hδ_nonneg hbound
      lieCorrectionZeroIVPerm R hR hP2
  have hT2 : (∑ i ∈ Finset.range 3,
      ‖iteratedCovGrad (I := I) g₀ 4 2 i T2‖ ^ 2) ≤ (Bt2 R) ^ 2 := by
    simpa only [T2] using htr2 g₁ P htie hδ_le hδ_nonneg hbound
      lieCorrectionZeroVectorBundleTracePermutation R hR hP2
  have hK2 : (∑ i ∈ Finset.range 3,
      ‖iteratedCovGrad (I := I) g₀ 0 3 i K‖ ^ 2) ≤ (R + A) ^ 2 := by
    simpa only [K] using (covariantJetNormSq_metricConnectionDifferenceLoweredCoefficient_self_le g₀ g₁ 2 P htie).trans hP3
  have hK1 : (∑ i ∈ Finset.range 2,
      ‖iteratedCovGrad (I := I) g₀ 0 3 i K‖ ^ 2) ≤ R ^ 2 := by
    simpa only [K] using (covariantJetNormSq_metricConnectionDifferenceLoweredCoefficient_self_le g₀ g₁ 1 P htie).trans hP2
  have hVf : (∑ i ∈ Finset.range 3,
      ‖iteratedCovGrad (I := I) g₀ 0 1 i Vf‖ ^ 2) ≤ (Vb R (R + A)) ^ 2 := by
    simpa only [Vf, Vb] using hvprod T1 K (Bt1 R) (R + A)
      (hBt1 R hR) hRA hT1 hK2
  have hVs : (∑ i ∈ Finset.range 3,
      ‖iteratedCovGrad (I := I) g₀ 2 3 i Vs‖ ^ 2) ≤
        (sf 2 * Vb R (R + A)) ^ 2 := by
    simpa only [Vs, sf] using covariantJetNormSq_slotExtendIter_le_sq (m := 2)
      (I := I) (M := M) g₀ 0 1 2 Vf (Vb R (R + A)) hVf
  have hIv : (∑ i ∈ Finset.range 3,
      ‖iteratedCovGrad (I := I) g₀ 2 1 i Iv‖ ^ 2) ≤
        (Ib R (R + A)) ^ 2 := by
    simpa only [Iv, Ib] using hiprod T1i Vs (Bt1 R) (sf 2 * Vb R (R + A))
      (hBt1 R hR) (mul_nonneg (hsf 2) (hVb R hR (R + A) hRA)) hT1i hVs
  have hKs : (∑ i ∈ Finset.range 2,
      ‖iteratedCovGrad (I := I) g₀ 1 4 i Ks‖ ^ 2) ≤
        (sf 1 * R) ^ 2 := by
    simpa only [Ks, sf] using covariantJetNormSq_slotExtendIter_le_sq (m := 1)
      (I := I) (M := M) g₀ 0 3 1 K R hK1
  have hInn : (∑ i ∈ Finset.range 2,
      ‖iteratedCovGrad (I := I) g₀ 2 4 i Inn‖ ^ 2) ≤
        (Nb R (R + A)) ^ 2 := by
    simpa only [Inn, Nb] using hnprod Ks Iv (sf 1 * R) (Ib R (R + A))
      (mul_nonneg (hsf 1) hR)
      (hIb R hR (R + A) hRA) hKs hIv
  have hOut : (∑ i ∈ Finset.range 2,
      ‖iteratedCovGrad (I := I) g₀ 2 2 i Out‖ ^ 2) ≤
        (Ob R (R + A)) ^ 2 := by
    simpa only [Out, Ob] using hoprod T2 Inn (Bt2 R) (Nb R (R + A))
      (hBt2 R hR) (hNb R hR (R + A) hRA) hT2 hInn
  rw [lieCorrectionZeroVectorBundle_eq_field (I := I) (M := M) g₀ g₁]
  have hT1_base : pureTrace g₀ g₁ 1 = T1 := by
    exact (reindexCoefficientInputSlots_refl_local g₀ 3 1
      (pureTrace g₀ g₁ 1)).symm
  have hVFlat : lieCorrectionZeroVFlat (I := I) (M := M) g₀ g₁ g₀ = Vf := by
    rw [lieCorrectionZeroVFlat, hT1_base]
  have hT1i_def :
      reindexCoefficientInputSlots (I := I) (M := M) g₀ 3 1
        (pureTrace g₀ g₁ 1)
          lieCorrectionZeroIVPerm = T1i := by
    rfl
  have hVs_def : slotExtendIter (I := I) (M := M) g₀ 0 1 2 Vf = Vs := by
    rfl
  have hIV : lieCorrectionZeroIVField (I := I) (M := M) g₀ g₁ g₀ = Iv := by
    rw [lieCorrectionZeroIVField, hVFlat, hT1i_def, hVs_def]
  have hfield : lieCorrectionZeroVectorBundleField (I := I) (M := M) g₀ g₁ =
      (2 : ℝ) • Out := by
    rw [lieCorrectionZeroVectorBundleField, hIV]
  rw [hfield]
  change covariantJetNormSq g₀ 1 ((2 : ℝ) • Out) ≤ _
  rw [covariantJetNormSq_smul, show (2 : ℝ) ^ 2 = 4 by norm_num]
  change 4 * (∑ i ∈ Finset.range 2,
      ‖iteratedCovGrad (I := I) g₀ 2 2 i Out‖ ^ 2) ≤
    (B0 R + B1 R * A) ^ 2
  calc
    _ ≤ 4 * (Ob R (R + A)) ^ 2 :=
      mul_le_mul_of_nonneg_left hOut (by norm_num)
    _ = (B0 R + B1 R * A) ^ 2 := by
      dsimp only [B0, B1, Ob, Nb, Ib, Vb]
      ring

theorem lieCorrectionZeroMixedConnection_h1_tame_bound
    (hDim : Module.finrank ℝ E = 3)
    (g₀ gB : SmoothRiemannianMetric I M) {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ B0 B1 : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B0 R) ∧
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B1 R) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w +
            ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ_nonneg : 0 ≤ δ)
        (_hbound : metricCauchySchwarzBound (I := I) (M := M) g₀
          (ccTensorBilinSymm (I := I) g₀ P) δ)
        (R A : ℝ), 0 ≤ R → 0 ≤ A →
        (∑ j ∈ Finset.range 3,
          ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) ≤ R ^ 2 →
        ‖iteratedCovGrad (I := I) g₀ 0 2 3 P‖ ≤ A →
        (∑ i ∈ Finset.range 2,
          ‖iteratedCovGrad (I := I) g₀ 2 2 i
            (lieCorrectionZeroMixedConnection (I := I) (M := M) g₀ g₁ gB)‖ ^ 2) ≤
          (B0 R + B1 R * A) ^ 2 := by
  classical
  obtain ⟨Bt2, hBt2, htr2⟩ := trace_h2 (I := I) (M := M) 2 hDim g₀ hδ₀
  obtain ⟨Bt3, hBt3, htr3⟩ := trace_h2 (I := I) (M := M) 3 hDim g₀ hδ₀
  obtain ⟨Bt4, hBt4, htr4⟩ := trace_h2 (I := I) (M := M) 4 hDim g₀ hδ₀
  obtain ⟨L, hL, hkbg⟩ := exists_metricConnectionDifferenceLoweredCoefficient_jet_le hDim g₀ gB
  let BK (R : ℝ) := R + L R
  have hBK (R : ℝ) (hR : 0 ≤ R) : 0 ≤ BK R := add_nonneg hR (hL R hR)
  obtain ⟨Cq, hCq, hqprod⟩ := operator_field_composition_h2_h2_to_h2_bound
    (I := I) (M := M) hDim g₀ 2 5 3
  obtain ⟨Cn, hCn, hnprod⟩ := app_h1h2
    (I := I) (M := M) hDim g₀ 2 3 6
  obtain ⟨Cm, hCm, hmprod⟩ := app_h2h1
    (I := I) (M := M) hDim g₀ 2 6 4
  obtain ⟨Co, hCo, hoprod⟩ := app_h2h1
    (I := I) (M := M) hDim g₀ 2 4 2
  let sf : ℕ → ℝ := fun w ↦ Real.sqrt ((Module.finrank ℝ E : ℝ) ^ w)
  let Qb : ℝ → ℝ → ℝ := fun R J ↦ Cq * Bt3 R * (sf 2 * J)
  let Nb : ℝ → ℝ → ℝ := fun R J ↦ Cn * (sf 3 * BK R) * Qb R J
  let Mb : ℝ → ℝ → ℝ := fun R J ↦ Cm * Bt4 R * Nb R J
  let Ob : ℝ → ℝ → ℝ := fun R J ↦ Co * Bt2 R * Mb R J
  let B0 : ℝ → ℝ := fun R ↦ 4 * Ob R R
  let B1 : ℝ → ℝ := fun R ↦ 4 * Ob R 1
  have hsf : ∀ w : ℕ, 0 ≤ sf w := fun w ↦ Real.sqrt_nonneg _
  have hQb : ∀ R : ℝ, 0 ≤ R → ∀ J : ℝ, 0 ≤ J → 0 ≤ Qb R J := by
    intro R hR J hJ
    exact mul_nonneg (mul_nonneg hCq (hBt3 R hR))
      (mul_nonneg (hsf 2) hJ)
  have hNb : ∀ R : ℝ, 0 ≤ R → ∀ J : ℝ, 0 ≤ J → 0 ≤ Nb R J := by
    intro R hR J hJ
    exact mul_nonneg (mul_nonneg hCn (mul_nonneg (hsf 3) (hBK R hR)))
      (hQb R hR J hJ)
  have hMb : ∀ R : ℝ, 0 ≤ R → ∀ J : ℝ, 0 ≤ J → 0 ≤ Mb R J := by
    intro R hR J hJ
    exact mul_nonneg (mul_nonneg hCm (hBt4 R hR)) (hNb R hR J hJ)
  have hOb : ∀ R : ℝ, 0 ≤ R → ∀ J : ℝ, 0 ≤ J → 0 ≤ Ob R J := by
    intro R hR J hJ
    exact mul_nonneg (mul_nonneg hCo (hBt2 R hR)) (hMb R hR J hJ)
  refine ⟨B0, B1, fun R hR ↦
      mul_nonneg (by norm_num) (hOb R hR R hR),
    fun R hR ↦ mul_nonneg (by norm_num) (hOb R hR 1 zero_le_one), ?_⟩
  intro g₁ P htie δ hδ_le hδ_nonneg hbound R A hR hA hP2 htop
  have hRA : 0 ≤ R + A := add_nonneg hR hA
  have htop2 : ‖iteratedCovGrad (I := I) g₀ 0 2 3 P‖ ^ 2 ≤ A ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htop 2
  have hP3 : (∑ j ∈ Finset.range 4,
      ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) ≤ (R + A) ^ 2 := by
    calc
      _ = (∑ j ∈ Finset.range 3,
          ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) +
          ‖iteratedCovGrad (I := I) g₀ 0 2 3 P‖ ^ 2 := by
            rw [show (4 : ℕ) = 3 + 1 by norm_num, Finset.sum_range_succ]
      _ ≤ R ^ 2 + A ^ 2 := add_le_add hP2 htop2
      _ ≤ (R + A) ^ 2 := by nlinarith [mul_nonneg hR hA]
  let T2a : SmoothCcTensor g₀ 4 2 :=
    reindexedPureTrace g₀ g₁ 2 lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne
  let T2b : SmoothCcTensor g₀ 4 2 :=
    reindexedPureTrace g₀ g₁ 2
      (lieCorrectionZeroSwapOutPerm * lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne)
  let T3 : SmoothCcTensor g₀ 5 3 :=
    reindexedPureTrace g₀ g₁ 3 lieCorrectionZeroMixedConnectionPermutationCycleZeroOneFour
  let T4 : SmoothCcTensor g₀ 6 4 :=
    reindexedPureTrace g₀ g₁ 4 lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoThreeOne
  let K0 : SmoothCcTensor g₀ 0 3 :=
    metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g₀ g₁ g₀
  let KB : SmoothCcTensor g₀ 0 3 :=
    metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g₀ g₁ gB
  let K0s : SmoothCcTensor g₀ 2 5 :=
    slotExtendIter (I := I) (M := M) g₀ 0 3 2 K0
  let Q : SmoothCcTensor g₀ 2 3 :=
    ccOperatorFieldComp (I := I) (M := M) g₀ 2 5 3 T3 K0s
  let KBs : SmoothCcTensor g₀ 3 6 :=
    slotExtendIter (I := I) (M := M) g₀ 0 3 3 KB
  let N : SmoothCcTensor g₀ 2 6 :=
    ccOperatorFieldComp (I := I) (M := M) g₀ 2 3 6 KBs Q
  let Mid : SmoothCcTensor g₀ 2 4 :=
    ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 4 T4 N
  let Oa : SmoothCcTensor g₀ 2 2 :=
    ccOperatorFieldComp (I := I) (M := M) g₀ 2 4 2 T2a Mid
  let Ob' : SmoothCcTensor g₀ 2 2 :=
    ccOperatorFieldComp (I := I) (M := M) g₀ 2 4 2 T2b Mid
  have hT2a : (∑ i ∈ Finset.range 3,
      ‖iteratedCovGrad (I := I) g₀ 4 2 i T2a‖ ^ 2) ≤ (Bt2 R) ^ 2 := by
    simpa only [T2a] using htr2 g₁ P htie hδ_le hδ_nonneg hbound
      lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne R hR hP2
  have hT2b : (∑ i ∈ Finset.range 3,
      ‖iteratedCovGrad (I := I) g₀ 4 2 i T2b‖ ^ 2) ≤ (Bt2 R) ^ 2 := by
    simpa only [T2b] using htr2 g₁ P htie hδ_le hδ_nonneg hbound
      (lieCorrectionZeroSwapOutPerm * lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne) R hR hP2
  have hT3 : (∑ i ∈ Finset.range 3,
      ‖iteratedCovGrad (I := I) g₀ 5 3 i T3‖ ^ 2) ≤ (Bt3 R) ^ 2 := by
    simpa only [T3] using htr3 g₁ P htie hδ_le hδ_nonneg hbound
      lieCorrectionZeroMixedConnectionPermutationCycleZeroOneFour R hR hP2
  have hT4 : (∑ i ∈ Finset.range 3,
      ‖iteratedCovGrad (I := I) g₀ 6 4 i T4‖ ^ 2) ≤ (Bt4 R) ^ 2 := by
    simpa only [T4] using htr4 g₁ P htie hδ_le hδ_nonneg hbound
      lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoThreeOne R hR hP2
  have hK0 : (∑ i ∈ Finset.range 3,
      ‖iteratedCovGrad (I := I) g₀ 0 3 i K0‖ ^ 2) ≤ (R + A) ^ 2 := by
    simpa only [K0] using (covariantJetNormSq_metricConnectionDifferenceLoweredCoefficient_self_le g₀ g₁ 2 P htie).trans hP3
  have hKB : (∑ i ∈ Finset.range 2,
      ‖iteratedCovGrad (I := I) g₀ 0 3 i KB‖ ^ 2) ≤ (BK R) ^ 2 := by
    simpa only [KB] using hkbg g₁ P htie 1 (by decide) R R hR hR hP2 hP2
  have hK0s : (∑ i ∈ Finset.range 3,
      ‖iteratedCovGrad (I := I) g₀ 2 5 i K0s‖ ^ 2) ≤
        (sf 2 * (R + A)) ^ 2 := by
    simpa only [K0s, sf] using covariantJetNormSq_slotExtendIter_le_sq (m := 2)
      (I := I) (M := M) g₀ 0 3 2 K0 (R + A) hK0
  have hQ : (∑ i ∈ Finset.range 3,
      ‖iteratedCovGrad (I := I) g₀ 2 3 i Q‖ ^ 2) ≤
        (Qb R (R + A)) ^ 2 := by
    simpa only [Q, Qb] using hqprod T3 K0s (Bt3 R) (sf 2 * (R + A))
      (hBt3 R hR) (mul_nonneg (hsf 2) hRA) hT3 hK0s
  have hKBs : (∑ i ∈ Finset.range 2,
      ‖iteratedCovGrad (I := I) g₀ 3 6 i KBs‖ ^ 2) ≤
        (sf 3 * BK R) ^ 2 := by
    simpa only [KBs, sf] using covariantJetNormSq_slotExtendIter_le_sq (m := 1)
      (I := I) (M := M) g₀ 0 3 3 KB (BK R) hKB
  have hN : (∑ i ∈ Finset.range 2,
      ‖iteratedCovGrad (I := I) g₀ 2 6 i N‖ ^ 2) ≤
        (Nb R (R + A)) ^ 2 := by
    simpa only [N, Nb] using hnprod KBs Q (sf 3 * BK R) (Qb R (R + A))
      (mul_nonneg (hsf 3) (hBK R hR)) (hQb R hR (R + A) hRA) hKBs hQ
  have hMid : (∑ i ∈ Finset.range 2,
      ‖iteratedCovGrad (I := I) g₀ 2 4 i Mid‖ ^ 2) ≤
        (Mb R (R + A)) ^ 2 := by
    simpa only [Mid, Mb] using hmprod T4 N (Bt4 R) (Nb R (R + A))
      (hBt4 R hR) (hNb R hR (R + A) hRA) hT4 hN
  have hOa : (∑ i ∈ Finset.range 2,
      ‖iteratedCovGrad (I := I) g₀ 2 2 i Oa‖ ^ 2) ≤
        (Ob R (R + A)) ^ 2 := by
    simpa only [Oa, Ob] using hoprod T2a Mid (Bt2 R) (Mb R (R + A))
      (hBt2 R hR) (hMb R hR (R + A) hRA) hT2a hMid
  have hOb' : (∑ i ∈ Finset.range 2,
      ‖iteratedCovGrad (I := I) g₀ 2 2 i Ob'‖ ^ 2) ≤
        (Ob R (R + A)) ^ 2 := by
    simpa only [Ob', Ob] using hoprod T2b Mid (Bt2 R) (Mb R (R + A))
      (hBt2 R hR) (hMb R hR (R + A) hRA) hT2b hMid
  have hsum := (covariantJetNormSq_add_le g₀ 1 Oa Ob').trans
    (mul_le_mul_of_nonneg_left (add_le_add hOa hOb') (by norm_num))
  rw [lieCorrectionZeroMixedConnection_eq_lieCorrectionZeroMixedConnectionField (I := I) (M := M) g₀ g₁ gB]
  have hInner : lieCorrectionZeroMixedConnectionInnerField (I := I) (M := M) g₀ g₁ = Q := by
    rw [lieCorrectionZeroMixedConnectionInnerField]
  have hLifted : lieCorrectionZeroMixedConnectionLiftedField (I := I) (M := M) g₀ g₁ gB = N := by
    rw [lieCorrectionZeroMixedConnectionLiftedField, hInner]
  have hOuter : lieCorrectionZeroMixedConnectionOuterField (I := I) (M := M) g₀ g₁ gB = Mid := by
    rw [lieCorrectionZeroMixedConnectionOuterField, hLifted]
  have hHalfA : lieCorrectionZeroMixedConnectionHalfField (I := I) (M := M) g₀ g₁ gB
      lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne = Oa := by
    rw [lieCorrectionZeroMixedConnectionHalfField, hOuter]
  have hHalfB : lieCorrectionZeroMixedConnectionHalfField (I := I) (M := M) g₀ g₁ gB
      (lieCorrectionZeroSwapOutPerm * lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne) = Ob' := by
    rw [lieCorrectionZeroMixedConnectionHalfField, hOuter]
  have hfield : lieCorrectionZeroMixedConnectionField (I := I) (M := M) g₀ g₁ gB =
      (2 : ℝ) • (Oa + Ob') := by
    rw [lieCorrectionZeroMixedConnectionField, hHalfA, hHalfB]
  rw [hfield]
  change covariantJetNormSq g₀ 1 ((2 : ℝ) • (Oa + Ob')) ≤ _
  rw [covariantJetNormSq_smul, show (2 : ℝ) ^ 2 = 4 by norm_num]
  change 4 * (∑ i ∈ Finset.range 2,
      ‖iteratedCovGrad (I := I) g₀ 2 2 i (Oa + Ob')‖ ^ 2) ≤
    (B0 R + B1 R * A) ^ 2
  calc
    _ ≤ 4 * (2 * ((Ob R (R + A)) ^ 2 + (Ob R (R + A)) ^ 2)) :=
      mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ = (B0 R + B1 R * A) ^ 2 := by
      dsimp only [B0, B1, Ob, Mb, Nb, Qb]
      ring

theorem deTurckLieLowerOrderTail_h1_tame_bound
    (hDim : Module.finrank ℝ E = 3)
    (g₀ g_bg : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ B0 B1 : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B0 R) ∧
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B1 R) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w +
            ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ_nonneg : 0 ≤ δ)
        (_hbound : metricCauchySchwarzBound (I := I) (M := M) g₀
          (ccTensorBilinSymm (I := I) g₀ P) δ)
        (R A : ℝ), 0 ≤ R → 0 ≤ A →
        (∑ j ∈ Finset.range 3,
          ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) ≤ R ^ 2 →
        ‖iteratedCovGrad (I := I) g₀ 0 2 3 P‖ ≤ A →
        (∑ i ∈ Finset.range 2,
          ‖iteratedCovGrad (I := I) g₀ 2 2 i
            (deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g₀ g₁ g_bg +
              lieCorrectionZeroField (I := I) (M := M) g₀ g₁ g_bg)‖ ^ 2) ≤
          (B0 R + B1 R * A) ^ 2 := by
  classical
  obtain ⟨Bd0, Bd1, hBd0, hBd1, hdlb⟩ :=
    exists_deTurckLieCovariantDerivativeInsertion_backgroundDifference_covariantJetNormSq_one_tame_bound (I := I) (M := M) hDim g₀ g_bg hδ₀
  obtain ⟨Bi, hBi, hins⟩ :=
    insert_h1 (I := I) (M := M) hDim g₀ g_bg hδ₀
  obtain ⟨Bv0, Bv1, hBv0, hBv1, hvb⟩ :=
    lieCorrectionZeroVectorBundle_h1_tame_bound (I := I) (M := M) hDim g₀ hδ₀
  obtain ⟨Ba0, Ba1, hBa0, hBa1, ham⟩ :=
    lieCorrectionZeroMixedConnection_h1_tame_bound (I := I) (M := M) hDim g₀ g_bg hδ₀
  obtain ⟨Br0, Br1, hBr0, hBr1, hriem⟩ :=
    lieCorrectionZeroRiemann_h1_tame_bound (I := I) (M := M) hDim g₀ hδ₀
  let S0 : ℝ → ℝ := fun R ↦
    Bd0 R + Bi R + Bv0 R + Ba0 R + Br0 R
  let S1 : ℝ → ℝ := fun R ↦
    Bd1 R + Bv1 R + Ba1 R + Br1 R
  have hS0 : ∀ R : ℝ, 0 ≤ R → 0 ≤ S0 R := by
    intro R hR
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg
      (hBd0 R hR) (hBi R hR)) (hBv0 R hR)) (hBa0 R hR)) (hBr0 R hR)
  have hS1 : ∀ R : ℝ, 0 ≤ R → 0 ≤ S1 R := by
    intro R hR
    exact add_nonneg (add_nonneg (add_nonneg
      (hBd1 R hR) (hBv1 R hR)) (hBa1 R hR)) (hBr1 R hR)
  refine ⟨S0, S1, hS0, hS1, ?_⟩
  intro g₁ P htie δ hδ_le hδ_nonneg hbound R A hR hA hP2 htop
  let D : ℝ := Bd0 R + Bd1 R * A
  let Ins : ℝ := Bi R
  let V : ℝ := Bv0 R + Bv1 R * A
  let Am : ℝ := Ba0 R + Ba1 R * A
  let Rm : ℝ := Br0 R + Br1 R * A
  have hD : 0 ≤ D := add_nonneg (hBd0 R hR) (mul_nonneg (hBd1 R hR) hA)
  have hIns : 0 ≤ Ins := hBi R hR
  have hV : 0 ≤ V := add_nonneg (hBv0 R hR) (mul_nonneg (hBv1 R hR) hA)
  have hAm : 0 ≤ Am := add_nonneg (hBa0 R hR) (mul_nonneg (hBa1 R hR) hA)
  have hRm : 0 ≤ Rm := add_nonneg (hBr0 R hR) (mul_nonneg (hBr1 R hR) hA)
  have hDjet := hdlb g₁ P htie hδ_le hδ_nonneg hbound
    R A hR hA hP2 htop
  have hIjet := hins g₁ P htie hδ_le hδ_nonneg hbound R hR hP2
  have hVjet := hvb g₁ P htie hδ_le hδ_nonneg hbound
    R A hR hA hP2 htop
  have hAjet := ham g₁ P htie hδ_le hδ_nonneg hbound
    R A hR hA hP2 htop
  have hRjet := hriem g₁ P htie hδ_le hδ_nonneg hbound
    R A hR hA hP2 htop
  have hraw := deTurckLieLowerOrderTail_h1_bound_of_component_bounds (I := I) (M := M) g₀ g₁ g_bg
    D Ins V Am Rm (by simpa only [D] using hDjet)
    (by simpa only [Ins] using hIjet) (by simpa only [V] using hVjet)
    (by simpa only [Am] using hAjet) (by simpa only [Rm] using hRjet)
  rw [abs_of_nonneg hD, abs_of_nonneg hIns, abs_of_nonneg hV,
    abs_of_nonneg hAm, abs_of_nonneg hRm] at hraw
  refine hraw.trans_eq ?_
  dsimp only [S0, S1, D, Ins, V, Am, Rm]
  ring

set_option backward.isDefEq.respectTransparency true in
theorem ricciDeTurckRemainderZeroOrderCoefficient_h1_tame_bound_of_segment_bounds
    (hDim : Module.finrank ℝ E = 3)
    (g₀ g_bg : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀_nonneg : 0 ≤ δ₀) (hδ₀_lt : δ₀ < 1)
    (C2 C3 : ℝ) (hC2 : 0 ≤ C2) (hC3 : 0 ≤ C3)
    (hpath2 :
      ∀ (T T' : SmoothCcTensor g₀ 0 2) (R : ℝ), 0 ≤ R →
        ‖ccTensorToHs (I := I) (M := M) g₀ 2 (2 : ℝ) T‖ ≤ R →
        ‖ccTensorToHs (I := I) (M := M) g₀ 2 (2 : ℝ) T'‖ ≤ R →
        ∀ s : ℝ, s ∈ Set.Icc (0 : ℝ) 1 →
          (∑ j ∈ Finset.range 3,
            ‖iteratedCovGrad (I := I) g₀ 0 2 j
              (convexPerturbation (I := I) g₀ T T' s)‖ ^ 2) ≤
            (C2 * R) ^ 2)
    (hpath3 :
      ∀ (T T' : SmoothCcTensor g₀ 0 2) (R : ℝ), 0 ≤ R →
        ‖ccTensorToHs (I := I) (M := M) g₀ 2 (3 : ℝ) T‖ ≤ R →
        ‖ccTensorToHs (I := I) (M := M) g₀ 2 (3 : ℝ) T'‖ ≤ R →
        ∀ s : ℝ, s ∈ Set.Icc (0 : ℝ) 1 →
          (∑ j ∈ Finset.range 4,
            ‖iteratedCovGrad (I := I) g₀ 0 2 j
              (convexPerturbation (I := I) g₀ T T' s)‖ ^ 2) ≤
            (C3 * R) ^ 2) :
    ∃ B0 B1 : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B0 R) ∧
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B1 R) ∧
      ∀ (T T' : SmoothCcTensor g₀ 0 2)
        (hδ : gFibreOpBound (I := I) (M := M) g₀
          (ccTensorBilinSymm (I := I) g₀ T) δ₀)
        (hδ' : gFibreOpBound (I := I) (M := M) g₀
          (ccTensorBilinSymm (I := I) g₀ T') δ₀)
        (R A : ℝ), 0 ≤ R → 0 ≤ A →
        ‖ccTensorToHs (I := I) (M := M) g₀ 2 (2 : ℝ) T‖ ≤ R →
        ‖ccTensorToHs (I := I) (M := M) g₀ 2 (2 : ℝ) T'‖ ≤ R →
        ‖ccTensorToHs (I := I) (M := M) g₀ 2 (3 : ℝ) T‖ ≤ A →
        ‖ccTensorToHs (I := I) (M := M) g₀ 2 (3 : ℝ) T'‖ ≤ A →
        ∀ s : ℝ, s ∈ Set.Icc (0 : ℝ) 1 →
          (∑ i ∈ Finset.range 2,
            ‖iteratedCovGrad (I := I) g₀ 2 2 i
              (ricciDeTurckRemainderZeroOrderCoefficient (I := I) (M := M) g₀ g_bg
                T T' hδ hδ' s)‖ ^ 2) ≤
            (B0 R + B1 R * A) ^ 2 := by
  classical
  obtain ⟨Br0, Br1, hBr0, hBr1, hric⟩ :=
    linearizedRicciConnectionDifferenceOrder0CoeffField_h1_tame_bound (I := I) (M := M) hDim g₀ hδ₀_lt
  obtain ⟨Bd0, Bd1, hBd0, hBd1, hdla⟩ :=
    exists_deTurckLieConnectionDifferenceDerivativeCoefficient_covariantJetNormSq_one_tame_bound (I := I) (M := M) hDim g₀ g_bg hδ₀_lt
  obtain ⟨Bt0, Bt1, hBt0, hBt1, htail⟩ :=
    deTurckLieLowerOrderTail_h1_tame_bound (I := I) (M := M) hDim g₀ g_bg hδ₀_lt
  let R0 : ℝ → ℝ := fun R ↦ Br0 (C2 * R)
  let R1 : ℝ → ℝ := fun R ↦ Br1 (C2 * R) * C3
  let D0 : ℝ → ℝ := fun R ↦ Bd0 (C2 * R)
  let D1 : ℝ → ℝ := fun R ↦ Bd1 (C2 * R) * C3
  let T0 : ℝ → ℝ := fun R ↦ Bt0 (C2 * R)
  let T1 : ℝ → ℝ := fun R ↦ Bt1 (C2 * R) * C3
  let B0 : ℝ → ℝ := fun R ↦ 2 * R0 R + D0 R + T0 R
  let B1 : ℝ → ℝ := fun R ↦ 2 * R1 R + D1 R + T1 R
  have hCR : ∀ R : ℝ, 0 ≤ R → 0 ≤ C2 * R := fun R hR ↦
    mul_nonneg hC2 hR
  have hR0 : ∀ R : ℝ, 0 ≤ R → 0 ≤ R0 R := fun R hR ↦
    hBr0 (C2 * R) (hCR R hR)
  have hR1 : ∀ R : ℝ, 0 ≤ R → 0 ≤ R1 R := fun R hR ↦
    mul_nonneg (hBr1 (C2 * R) (hCR R hR)) hC3
  have hD0 : ∀ R : ℝ, 0 ≤ R → 0 ≤ D0 R := fun R hR ↦
    hBd0 (C2 * R) (hCR R hR)
  have hD1 : ∀ R : ℝ, 0 ≤ R → 0 ≤ D1 R := fun R hR ↦
    mul_nonneg (hBd1 (C2 * R) (hCR R hR)) hC3
  have hT0 : ∀ R : ℝ, 0 ≤ R → 0 ≤ T0 R := fun R hR ↦
    hBt0 (C2 * R) (hCR R hR)
  have hT1 : ∀ R : ℝ, 0 ≤ R → 0 ≤ T1 R := fun R hR ↦
    mul_nonneg (hBt1 (C2 * R) (hCR R hR)) hC3
  refine ⟨B0, B1, fun R hR ↦
      add_nonneg (add_nonneg (mul_nonneg (by norm_num) (hR0 R hR)) (hD0 R hR)) (hT0 R hR),
    fun R hR ↦
      add_nonneg (add_nonneg (mul_nonneg (by norm_num) (hR1 R hR)) (hD1 R hR)) (hT1 R hR), ?_⟩
  intro T T' hδ hδ' R A hR hA hT2 hT2' hT3 hT3' s hs
  let P : SmoothCcTensor g₀ 0 2 := convexPerturbation (I := I) g₀ T T' s
  let g₁ : SmoothRiemannianMetric I M := metricPerturbationPath (I := I) g₀ T T' hδ hδ' s
  have hlow : 0 ≤ C2 * R := mul_nonneg hC2 hR
  have hhigh : 0 ≤ C3 * A := mul_nonneg hC3 hA
  have hP2 : (∑ j ∈ Finset.range 3,
      ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) ≤ (C2 * R) ^ 2 := by
    simpa only [P] using hpath2 T T' R hR hT2 hT2' s hs
  have hP3 : (∑ j ∈ Finset.range 4,
      ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) ≤ (C3 * A) ^ 2 := by
    simpa only [P] using hpath3 T T' A hA hT3 hT3' s hs
  have hsingle : ‖iteratedCovGrad (I := I) g₀ 0 2 3 P‖ ^ 2 ≤
      ∑ j ∈ Finset.range 4,
        ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2 := by
    have hmem : 3 ∈ Finset.range 4 := by norm_num
    exact Finset.single_le_sum
      (f := fun j : ℕ => ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2)
      (fun j _ => sq_nonneg _) hmem
  have htopSq : ‖iteratedCovGrad (I := I) g₀ 0 2 3 P‖ ^ 2 ≤
      (C3 * A) ^ 2 := hsingle.trans hP3
  have htop : ‖iteratedCovGrad (I := I) g₀ 0 2 3 P‖ ≤ C3 * A := by
    nlinarith [htopSq, hhigh,
      norm_nonneg (iteratedCovGrad (I := I) g₀ 0 2 3 P)]
  have hPbound : gFibreOpBound (I := I) (M := M) g₀
      (ccTensorBilinSymm (I := I) g₀ P) δ₀ := by
    have h := convexPerturbation_gFibreOpBound
      (I := I) (M := M) g₀ T T' hδ hδ' hs.1 hs.2
    have hscalar : (1 - s) * δ₀ + s * δ₀ = δ₀ := by ring
    rw [hscalar] at h
    simpa only [P] using h
  have htie : ∀ (y : M) (v w : TangentSpace I y),
      g₁.inner y v w = g₀.inner y v w +
        ccTensorBilinSymm (I := I) g₀ P y v w := by
    intro y v w
    simpa only [g₁, P] using metricPerturbationPath_inner_of_mem
      (I := I) g₀ T T' hδ hδ'
        (Icc_subset_metricPerturbationPathDomain hδ₀_lt hδ₀_lt hs) y v w
  let Ric : SmoothCcTensor g₀ 2 2 :=
    linearizedRicciConnectionDifferenceOrder0CoeffField (I := I) (M := M) g₀ g₁
  let DLa : SmoothCcTensor g₀ 2 2 :=
    deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g₀ g₁ g_bg
  let Tail : SmoothCcTensor g₀ 2 2 :=
    deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g₀ g₁ g_bg +
      lieCorrectionZeroField (I := I) (M := M) g₀ g₁ g_bg
  let RB : ℝ := R0 R + R1 R * A
  let DB : ℝ := D0 R + D1 R * A
  let TB : ℝ := T0 R + T1 R * A
  have hRB : 0 ≤ RB := add_nonneg (hR0 R hR) (mul_nonneg (hR1 R hR) hA)
  have hDB : 0 ≤ DB := add_nonneg (hD0 R hR) (mul_nonneg (hD1 R hR) hA)
  have hTB : 0 ≤ TB := add_nonneg (hT0 R hR) (mul_nonneg (hT1 R hR) hA)
  have hRicRaw := hric g₁ P htie (_hδ_le := le_rfl) hδ₀_nonneg hPbound
    (C2 * R) (C3 * A) hlow hhigh hP2 htop
  have hRic : (∑ i ∈ Finset.range 2,
      ‖iteratedCovGrad (I := I) g₀ 2 2 i Ric‖ ^ 2) ≤ RB ^ 2 := by
    simpa only [Ric, RB, R0, R1, mul_assoc] using hRicRaw
  have hDlaRaw := hdla g₁ P htie (_hδ_le := le_rfl) hδ₀_nonneg hPbound
    (C2 * R) (C3 * A) hlow hhigh hP2 htop
  have hDla : (∑ i ∈ Finset.range 2,
      ‖iteratedCovGrad (I := I) g₀ 2 2 i DLa‖ ^ 2) ≤ DB ^ 2 := by
    simpa only [DLa, DB, D0, D1, mul_assoc] using hDlaRaw
  have hTailRaw := htail g₁ P htie (_hδ_le := le_rfl) hδ₀_nonneg hPbound
    (C2 * R) (C3 * A) hlow hhigh hP2 htop
  have hTail : (∑ i ∈ Finset.range 2,
      ‖iteratedCovGrad (I := I) g₀ 2 2 i Tail‖ ^ 2) ≤ TB ^ 2 := by
    simpa only [Tail, TB, T0, T1, mul_assoc] using hTailRaw
  have hraw := ricciDeTurckRemainderZeroOrderCoefficient_h1_bound_of_component_bounds
    (I := I) (M := M) g₀ g_bg T T' hδ hδ' s RB DB TB (by simpa only [Ric, g₁] using hRic)
    (by simpa only [DLa, g₁] using hDla) (by simpa only [Tail, g₁] using hTail)
  rw [abs_of_nonneg hRB, abs_of_nonneg hDB, abs_of_nonneg hTB] at hraw
  refine hraw.trans_eq ?_
  dsimp only [RB, DB, TB, B0, B1]
  ring

theorem ricciDeTurckRemainderZeroOrderCoefficient_h1_tame_bound
    (hDim : Module.finrank ℝ E = 3)
    (g₀ g_bg : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀_nonneg : 0 ≤ δ₀) (hδ₀_lt : δ₀ < 1) :
    ∃ B0 B1 : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B0 R) ∧
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B1 R) ∧
      ∀ (T T' : SmoothCcTensor g₀ 0 2)
        (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀
          (ccTensorBilinSymm (I := I) g₀ T) δ₀)
        (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀
          (ccTensorBilinSymm (I := I) g₀ T') δ₀)
        (R A : ℝ), 0 ≤ R → 0 ≤ A →
        ‖ccTensorToHs (I := I) (M := M) g₀ 2 (2 : ℝ) T‖ ≤ R →
        ‖ccTensorToHs (I := I) (M := M) g₀ 2 (2 : ℝ) T'‖ ≤ R →
        ‖ccTensorToHs (I := I) (M := M) g₀ 2 (3 : ℝ) T‖ ≤ A →
        ‖ccTensorToHs (I := I) (M := M) g₀ 2 (3 : ℝ) T'‖ ≤ A →
        ∀ s : ℝ, s ∈ Set.Icc (0 : ℝ) 1 →
          (∑ i ∈ Finset.range 2,
            ‖iteratedCovGrad (I := I) g₀ 2 2 i
              (ricciDeTurckRemainderZeroOrderCoefficient (I := I) (M := M) g₀ g_bg
                T T' hδ hδ' s)‖ ^ 2) ≤
            (B0 R + B1 R * A) ^ 2 := by
  obtain ⟨C2, hC2, hpath2⟩ := exists_covariantJetNormSq_convexPerturbation_le g₀ 2
  obtain ⟨C3, hC3, hpath3⟩ := exists_covariantJetNormSq_convexPerturbation_le g₀ 3
  exact ricciDeTurckRemainderZeroOrderCoefficient_h1_tame_bound_of_segment_bounds
    hDim g₀ g_bg hδ₀_nonneg hδ₀_lt C2 C3 hC2 hC3 hpath2 hpath3

theorem ricciDeTurckRemainderZeroOrderCoefficient_h1_bound
    (hDim : Module.finrank ℝ E = 3)
    (g₀ g_bg : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀_nonneg : 0 ≤ δ₀) (hδ₀_lt : δ₀ < 1) :
    ∃ B : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B R) ∧
      ∀ (T T' : SmoothCcTensor g₀ 0 2)
        (hδ : metricCauchySchwarzBound g₀
          (ccTensorBilinSymm g₀ T) δ₀)
        (hδ' : metricCauchySchwarzBound g₀
          (ccTensorBilinSymm g₀ T') δ₀)
        (R : ℝ), 0 ≤ R →
        ‖ccTensorToHs g₀ 2 (3 : ℝ) T‖ ≤ R →
        ‖ccTensorToHs g₀ 2 (3 : ℝ) T'‖ ≤ R →
        ∀ s : ℝ, s ∈ Set.Icc (0 : ℝ) 1 →
          (∑ i ∈ Finset.range 2,
            ‖iteratedCovGrad g₀ 2 2 i
              (ricciDeTurckRemainderZeroOrderCoefficient g₀ g_bg
                T T' hδ hδ' s)‖ ^ 2) ≤ (B R) ^ 2 := by
  obtain ⟨B₀, B₁, h₀, h₁, h⟩ :=
    ricciDeTurckRemainderZeroOrderCoefficient_h1_tame_bound hDim g₀ g_bg hδ₀_nonneg hδ₀_lt
  refine ⟨fun R => B₀ R + B₁ R * R,
    fun R hR => add_nonneg (h₀ R hR) (mul_nonneg (h₁ R hR) hR), ?_⟩
  intro T T' hδ hδ' R hR hT hT'
  exact h T T' hδ hδ' R R hR hR
    ((ccToHs_norm_mono g₀ 2 (by norm_num : (2 : ℝ) ≤ 3) T).trans hT)
    ((ccToHs_norm_mono g₀ 2 (by norm_num : (2 : ℝ) ≤ 3) T').trans hT') hT hT'

end DifferentialGeometry.PDE.RicciFlow
