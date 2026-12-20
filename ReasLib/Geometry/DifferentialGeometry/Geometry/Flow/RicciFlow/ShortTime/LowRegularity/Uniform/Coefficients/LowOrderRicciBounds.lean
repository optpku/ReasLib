/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.TensorHilbert.RicciDeTurck.ConnectionDifference.OrderZero.KernelJetGrid
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Uniform.Application.MixedTensorFirstSecondOrderBounds
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Uniform.Coefficients.SecondOrderBounds
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Uniform.Grid.TameBounds

set_option autoImplicit false

noncomputable section

open Bundle Manifold MeasureTheory Set DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.Connection
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.PDE.DeTurck.RicciLinearization
open DifferentialGeometry.Analysis.Spectral.MetricRealization

variable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

theorem linearizedRicciConnectionDifferenceOrder0CoeffField_h1_uniform_bound
    (hDim : Module.finrank ℝ E = 3)
    (gBase : SmoothRiemannianMetric I M) {Λ : ℝ} (hΛ : 1 ≤ Λ)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ B0 B1 : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B0 R) ∧
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B1 R) ∧
      ∀ g₀ : SmoothRiemannianMetric I M,
        MetricUniformEquivalentOn (I := I) Set.univ gBase g₀ Λ →
        MetricCovDerivOrderBoundOn (I := I) Set.univ 1 g₀ gBase Λ →
        MetricCovDerivOrderBoundOn (I := I) Set.univ 2 g₀ gBase Λ →
        ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2),
          (∀ (y : M) (v w : TangentSpace I y),
            g₁.inner y v w = g₀.inner y v w +
              ccTensorBilinSymm (I := I) g₀ P y v w) →
          ∀ {δ : ℝ}, δ ≤ δ₀ → 0 ≤ δ →
          gFibreOpBound (I := I) (M := M) g₀
              (ccTensorBilinSymm (I := I) g₀ P) δ →
          ∀ (R A : ℝ), 0 ≤ R → 0 ≤ A →
          (∑ j ∈ Finset.range 3,
            ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) ≤ R ^ 2 →
          ‖iteratedCovGrad (I := I) g₀ 0 2 3 P‖ ≤ A →
          (∑ i ∈ Finset.range 2,
            ‖iteratedCovGrad (I := I) g₀ 2 2 i
              (linearizedRicciConnectionDifferenceOrder0CoeffField
                (I := I) (M := M) g₀ g₁)‖ ^ 2) ≤
            (B0 R + B1 R * A) ^ 2 := by
  classical
  have hΛ0 : 0 ≤ Λ := le_trans (by norm_num) hΛ
  obtain ⟨Capp, hCapp, happ⟩ :=
    operatorFieldComposition_h2_uniform_bound (I := I) (M := M) hDim gBase hΛ 2 4 2
  obtain ⟨Bt, hBt, htrace⟩ :=
    trace_h2_uniform 2 hDim gBase hΛ0 hδ₀
  obtain ⟨Ck, hCk, hkerPt⟩ :=
    ricciOrderZeroKernel_grid_uniform (I := I) (M := M) hδ₀
  obtain ⟨Bk0, Bk1, hBk0, hBk1, hker⟩ :=
    h1_grid_uniform (I := I) (M := M) hDim gBase hΛ0
      (r := 2) (s := 4) Ck hCk
  let B0 : ℝ → ℝ := fun R => Capp * (2 * Bt R) * Bk0 R
  let B1 : ℝ → ℝ := fun R => Capp * (2 * Bt R) * Bk1 R
  refine ⟨B0, B1, fun R hR => by
    exact mul_nonneg
      (mul_nonneg hCapp (mul_nonneg (by norm_num) (hBt R hR)))
      (hBk0 R hR), fun R hR => by
    exact mul_nonneg
      (mul_nonneg hCapp (mul_nonneg (by norm_num) (hBt R hR)))
      (hBk1 R hR), ?_⟩
  intro g₀ hEq hjet1 hjet2 g₁ P htie δ hδ_le hδ_nonneg hbound
    R A hR hA hP2 htop
  have hkernel : (∑ i ∈ Finset.range 2,
      ‖iteratedCovGrad (I := I) g₀ 2 4 i
        (linearizedRicciConnectionDifferenceOrder0KernelField (I := I) g₀ g₁)‖ ^ 2) ≤
      (Bk0 R + Bk1 R * A) ^ 2 := by
    refine hker g₀ hEq hjet1 hjet2 P
      (linearizedRicciConnectionDifferenceOrder0KernelField (I := I) g₀ g₁)
      R A hR hA hP2 htop ?_
    intro i hi x
    simpa only [lowJetGrid, Combinatorics.antidiagonalTupleGrid] using
      hkerPt g₀ g₁ P htie hδ_le hδ_nonneg hbound i x
  have ht : covariantJetNormSq g₀ 2 (reindexedPureTrace g₀ g₁ 2 (Equiv.refl (Fin 4))) ≤
      (Bt R) ^ 2 :=
    htrace g₀ hEq hjet1 hjet2 g₁ P htie hδ_le hδ_nonneg hbound (Equiv.refl (Fin 4)) R hR hP2
  rw [reindexedPureTrace, covariantJetNormSq_reindexCoefficientInputSlots] at ht
  have hcast : covariantJetNormSq g₀ 2 (ricciCometricFourTraceCastG0 g₀ g₁) ≤ (2 * Bt R) ^ 2 :=
    (covariantJetNormSq_ricciFourTraceCombination_le g₀ 2 (pureTrace g₀ g₁ 2)).trans
      ((mul_le_mul_of_nonneg_left ht (by norm_num : (0 : ℝ) ≤ 4)).trans_eq (by ring))
  rw [linearizedRicciConnectionDifferenceOrder0CoeffField_eq_ricciCometricFourTrace_comp_kernelField
    (I := I) (M := M) g₀ g₁]
  have hout := happ g₀ hEq hjet1 hjet2
    (ricciCometricFourTraceCastG0 (I := I) g₀ g₁)
    (linearizedRicciConnectionDifferenceOrder0KernelField (I := I) g₀ g₁)
    (2 * Bt R) (Bk0 R + Bk1 R * A)
    (mul_nonneg (by norm_num) (hBt R hR))
    (add_nonneg (hBk0 R hR) (mul_nonneg (hBk1 R hR) hA))
    hcast hkernel
  have hsquare := pow_le_pow_left₀
    (norm_nonneg
      (⟨ccOperatorFieldComp (I := I) (M := M) g₀ 2 4 2
        (ricciCometricFourTraceCastG0 (I := I) g₀ g₁)
        (linearizedRicciConnectionDifferenceOrder0KernelField (I := I) g₀ g₁)⟩ :
          SmoothCcTensorH1 g₀ 2 2)) hout 2
  rw [smooth_cc_tensor_h1_norm_sq_eq_covariant_jet (I := I) (M := M) g₀ 2 2
    (ccOperatorFieldComp (I := I) (M := M) g₀ 2 4 2
      (ricciCometricFourTraceCastG0 (I := I) g₀ g₁)
      (linearizedRicciConnectionDifferenceOrder0KernelField (I := I) g₀ g₁))] at hsquare
  have houtJet : (∑ i ∈ Finset.range 2,
      ‖iteratedCovGrad (I := I) g₀ 2 2 i
        (ccOperatorFieldComp (I := I) (M := M) g₀ 2 4 2
          (ricciCometricFourTraceCastG0 (I := I) g₀ g₁)
          (linearizedRicciConnectionDifferenceOrder0KernelField (I := I) g₀ g₁))‖ ^ 2) ≤
      (Capp * (2 * Bt R) * (Bk0 R + Bk1 R * A)) ^ 2 := by
    simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      iteratedCovGrad_zero, iteratedCovGrad_succ, Nat.zero_add] using hsquare
  have hfactor :
      Capp * (2 * Bt R) * (Bk0 R + Bk1 R * A) =
        B0 R + B1 R * A := by
    simp only [B0, B1]
    ring
  rw [← hfactor]
  exact houtJet

end DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

end
