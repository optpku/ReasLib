/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Coefficients.JetBounds
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Uniform.Application.MixedTensorSecondOrderBounds
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Uniform.Coefficients.SecondOrderBounds
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Permutation.FiberNorm
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.TameEnvelope

open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Analysis.Spectral
    DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold MeasureTheory Set DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry.PDE.RicciFlow

open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure

open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.PDE.DeTurck.RicciLinearization
open DifferentialGeometry.Analysis.Spectral.MetricRealization

variable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

open DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

omit [NeZero (Module.finrank ℝ E)] in
/-- A single derivative order controls the two factors of the Ricci
connection term. In dimension three the two slot extensions cost three
and the Ricci kernel costs five in the unsquared norm. -/
private theorem ricci_order_one_factor_bounds (hDim : Module.finrank ℝ E = 3)
    (g₀ g₁ : SmoothRiemannianMetric I M) (m : ℕ) {X Y : ℝ}
    (ht : covariantJetNormSq g₀ m (reindexedPureTrace g₀ g₁ 2 (Equiv.refl (Fin 4))) ≤ X ^ 2)
    (hc : covariantJetNormSq g₀ m (metricLoweredConnectionDifferenceCoefficient g₀ g₁) ≤ Y ^ 2) :
    covariantJetNormSq g₀ m (ricciCometricFourTraceCastG0 g₀ g₁) ≤ (2 * X) ^ 2 ∧
    covariantJetNormSq g₀ m (linearizedRicciConnectionDifferenceOrder1KernelField g₀ g₁) ≤
      (15 * Y) ^ 2 := by
  constructor
  · rw [reindexedPureTrace, covariantJetNormSq_reindexCoefficientInputSlots] at ht
    refine (covariantJetNormSq_ricciFourTraceCombination_le g₀ m (pureTrace g₀ g₁ 2)).trans ?_
    exact (mul_le_mul_of_nonneg_left ht (by norm_num : (0 : ℝ) ≤ 4)).trans_eq (by ring)
  · have hcs : covariantJetNormSq g₀ m (connectionDifferenceSection g₁ g₀) ≤ Y ^ 2 := by
      unfold covariantJetNormSq at hc ⊢
      simp_rw [normSq_iteratedCovGrad_metricLoweredConnectionDifferenceCoefficient] at hc
      exact hc
    refine (covariantJetNormSq_ricciOrderOneKernel_le g₀
      (connectionDifferenceContravariantInsertionField g₀ g₁) m).trans ?_
    have h := covariantJetNormSq_connectionDifferenceContravariantInsertionField_le g₀ g₁ m
    rw [hDim] at h
    refine (mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left hcs (sq_nonneg _)))
      (by norm_num : (0 : ℝ) ≤ 25)).trans_eq ?_
    push_cast
    ring

theorem exists_linearizedRicciConnectionDifferenceOrderOneCoefficient_covariantJetNormSq_two_tame_bound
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
        (∑ j ∈ Finset.range 4,
          ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) ≤ A ^ 2 →
        (∑ i ∈ Finset.range 3,
          ‖iteratedCovGrad (I := I) g₀ 3 2 i
            (linearizedRicciConnectionDifferenceOrder1CoeffField
              (I := I) (M := M) g₀ g₁)‖ ^ 2) ≤
          (B0 R + B1 R * A) ^ 2 := by
  classical
  obtain ⟨Capp, hCapp, happ⟩ :=
    operator_field_composition_h2_h2_to_h2_bound (I := I) (M := M) hDim g₀ 3 4 2
  obtain ⟨Bt, hBt, htrace⟩ :=
    trace_h2 2 hDim g₀ hδ₀
  obtain ⟨Bc0, Bc1, hBc0, hBc1, hconn⟩ :=
    connLow_tame (I := I) (M := M) hDim g₀ hδ₀
  let B0 : ℝ → ℝ := fun R => Capp * (2 * Bt R) * (15 * Bc0 R)
  let B1 : ℝ → ℝ := fun R => Capp * (2 * Bt R) * (15 * Bc1 R)
  refine ⟨B0, B1, fun R hR => by
    exact mul_nonneg
      (mul_nonneg hCapp (mul_nonneg (by norm_num) (hBt R hR)))
      (mul_nonneg (by norm_num) (hBc0 R hR)), fun R hR => by
    exact mul_nonneg
      (mul_nonneg hCapp (mul_nonneg (by norm_num) (hBt R hR)))
      (mul_nonneg (by norm_num) (hBc1 R hR)), ?_⟩
  intro g₁ P htie δ hδ_le hδ_nonneg hbound R A hR hA hP2 hP3
  obtain ⟨hcast, hkernel'⟩ := ricci_order_one_factor_bounds hDim g₀ g₁ 2
    (htrace g₁ P htie hδ_le hδ_nonneg hbound (Equiv.refl (Fin 4)) R hR hP2)
    (hconn g₁ P htie hδ_le hδ_nonneg hbound R A hR hA hP2 hP3)
  rw [linearizedRicciConnectionDifferenceOrder1CoeffField_eq_ccOperatorFieldComp
    (I := I) (M := M) g₀ g₁]
  have hout := happ
      (ricciCometricFourTraceCastG0 (I := I) g₀ g₁)
      (linearizedRicciConnectionDifferenceOrder1KernelField (I := I) g₀ g₁)
      (2 * Bt R) (15 * (Bc0 R + Bc1 R * A))
      (mul_nonneg (by norm_num) (hBt R hR))
      (mul_nonneg (by norm_num)
        (add_nonneg (hBc0 R hR) (mul_nonneg (hBc1 R hR) hA)))
      hcast hkernel'
  have hfactor :
      Capp * (2 * Bt R) * (15 * (Bc0 R + Bc1 R * A)) =
        B0 R + B1 R * A := by
    simp only [B0, B1]
    ring
  rw [← hfactor]
  exact hout

theorem exists_uniform_linearizedRicciConnectionDifferenceOrder1CoeffField_jet_two_tame_bound
    {EU : Type*} [NormedAddCommGroup EU] [InnerProductSpace ℝ EU]
    [FiniteDimensional ℝ EU] [NeZero (Module.finrank ℝ EU)]
    {HU : Type*} [TopologicalSpace HU] {IU : ModelWithCorners ℝ EU HU}
    {MU : Type*} [TopologicalSpace MU] [ChartedSpace HU MU]
    [IsManifold IU ∞ MU] [CompactSpace MU] [IU.Boundaryless]
    [BoundarylessManifold IU MU] [T2Space MU] [SigmaCompactSpace MU]
    (hDim : Module.finrank ℝ EU = 3)
    (gBase : SmoothRiemannianMetric IU MU) {Λ : ℝ} (hΛ : 1 ≤ Λ)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ B0 B1 : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B0 R) ∧
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B1 R) ∧
      ∀ g₀ : SmoothRiemannianMetric IU MU,
        MetricUniformEquivalentOn (I := IU) Set.univ gBase g₀ Λ →
        MetricCovDerivOrderBoundOn (I := IU) Set.univ 1 g₀ gBase Λ →
        MetricCovDerivOrderBoundOn (I := IU) Set.univ 2 g₀ gBase Λ →
        ∀ (g₁ : SmoothRiemannianMetric IU MU) (P : SmoothCcTensor g₀ 0 2),
          (∀ (y : MU) (v w : TangentSpace IU y),
            g₁.inner y v w = g₀.inner y v w +
              ccTensorBilinSymm (I := IU) g₀ P y v w) →
          ∀ {δ : ℝ}, δ ≤ δ₀ → 0 ≤ δ →
          gFibreOpBound (I := IU) (M := MU) g₀
              (ccTensorBilinSymm (I := IU) g₀ P) δ →
          ∀ (R A : ℝ), 0 ≤ R → 0 ≤ A →
          (∑ j ∈ Finset.range 3,
            ‖iteratedCovGrad (I := IU) g₀ 0 2 j P‖ ^ 2) ≤ R ^ 2 →
          (∑ j ∈ Finset.range 4,
            ‖iteratedCovGrad (I := IU) g₀ 0 2 j P‖ ^ 2) ≤ A ^ 2 →
          (∑ i ∈ Finset.range 3,
            ‖iteratedCovGrad (I := IU) g₀ 3 2 i
              (linearizedRicciConnectionDifferenceOrder1CoeffField
                (I := IU) (M := MU) g₀ g₁)‖ ^ 2) ≤
            (B0 R + B1 R * A) ^ 2 := by
  let : CompleteSpace EU := FiniteDimensional.complete ℝ EU
  classical
  have hΛ0 : 0 ≤ Λ := le_trans (by norm_num) hΛ
  obtain ⟨Capp, hCapp, happ⟩ :=
    operatorFieldComposition_h2_h2_to_h2_uniform_bound (I := IU) (M := MU) hDim gBase hΛ 3 4 2
  obtain ⟨Bt, hBt, htrace⟩ :=
    trace_h2_uniform 2 hDim gBase hΛ0 hδ₀
  obtain ⟨Bc0, Bc1, hBc0, hBc1, hconn⟩ :=
    connLow_tame_uniform (I := IU) (M := MU) hDim gBase hΛ0 hδ₀
  let B0 : ℝ → ℝ := fun R => Capp * (2 * Bt R) * (15 * Bc0 R)
  let B1 : ℝ → ℝ := fun R => Capp * (2 * Bt R) * (15 * Bc1 R)
  refine ⟨B0, B1, fun R hR => by
    exact mul_nonneg
      (mul_nonneg hCapp (mul_nonneg (by norm_num) (hBt R hR)))
      (mul_nonneg (by norm_num) (hBc0 R hR)), fun R hR => by
    exact mul_nonneg
      (mul_nonneg hCapp (mul_nonneg (by norm_num) (hBt R hR)))
      (mul_nonneg (by norm_num) (hBc1 R hR)), ?_⟩
  intro g₀ hEq hjet1 hjet2 g₁ P htie δ hδ_le hδ_nonneg hbound
    R A hR hA hP2 hP3
  obtain ⟨hcast, hkernel'⟩ := ricci_order_one_factor_bounds hDim g₀ g₁ 2
    (htrace g₀ hEq hjet1 hjet2 g₁ P htie hδ_le hδ_nonneg hbound (Equiv.refl (Fin 4)) R hR hP2)
    (hconn g₀ hEq hjet1 hjet2 g₁ P htie hδ_le hδ_nonneg hbound R A hR hA hP2 hP3)
  rw [linearizedRicciConnectionDifferenceOrder1CoeffField_eq_ccOperatorFieldComp
    (I := IU) (M := MU) g₀ g₁]
  have hout := happ g₀ hEq hjet1 hjet2
      (ricciCometricFourTraceCastG0 (I := IU) g₀ g₁)
      (linearizedRicciConnectionDifferenceOrder1KernelField (I := IU) g₀ g₁)
      (2 * Bt R) (15 * (Bc0 R + Bc1 R * A))
      (mul_nonneg (by norm_num) (hBt R hR))
      (mul_nonneg (by norm_num)
        (add_nonneg (hBc0 R hR) (mul_nonneg (hBc1 R hR) hA)))
      hcast hkernel'
  have hfactor :
      Capp * (2 * Bt R) * (15 * (Bc0 R + Bc1 R * A)) =
        B0 R + B1 R * A := by
    simp only [B0, B1]
    ring
  rw [← hfactor]
  exact hout

theorem exists_linearizedRicciConnectionDifferenceOrderOneCoefficient_covariantJetNormSq_two_bound
    (hDim : Module.finrank ℝ E = 3)
    (g₀ : SmoothRiemannianMetric I M) {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ B : ℝ → ℝ,
      (∀ A : ℝ, 0 ≤ A → 0 ≤ B A) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w +
            ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ_nonneg : 0 ≤ δ)
        (_hbound : metricCauchySchwarzBound (I := I) (M := M) g₀
          (ccTensorBilinSymm (I := I) g₀ P) δ)
        (A : ℝ), 0 ≤ A →
        (∑ j ∈ Finset.range 4,
          ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) ≤ A ^ 2 →
        (∑ i ∈ Finset.range 3,
          ‖iteratedCovGrad (I := I) g₀ 3 2 i
            (linearizedRicciConnectionDifferenceOrder1CoeffField
              (I := I) (M := M) g₀ g₁)‖ ^ 2) ≤ (B A) ^ 2 := by
  obtain ⟨B0, B1, hB0, hB1, htame⟩ :=
    exists_linearizedRicciConnectionDifferenceOrderOneCoefficient_covariantJetNormSq_two_tame_bound (I := I) (M := M) hDim g₀ hδ₀
  let B : ℝ → ℝ := fun A => B0 A + B1 A * A
  refine ⟨B, fun A hA =>
    add_nonneg (hB0 A hA) (mul_nonneg (hB1 A hA) hA), ?_⟩
  intro g₁ P htie δ hδ_le hδ_nonneg hbound A hA hP3
  have hP2 : (∑ j ∈ Finset.range 3,
      ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) ≤ A ^ 2 := by
    exact (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_subset_range.mpr (by omega))
      (fun j _ _ => sq_nonneg _)).trans hP3
  simpa only [B] using htame g₁ P htie hδ_le hδ_nonneg hbound
    A A hA hA hP2 hP3

end DifferentialGeometry.PDE.RicciFlow

end
