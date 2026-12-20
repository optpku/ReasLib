/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.Remainder.TameLipschitz.KernelTopOrderBounds
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.Remainder.TameLipschitz.BackgroundBounds
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.MetricPrincipalDefect.CurvatureContraction
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section

open MeasureTheory Set Filter Topology Bundle Manifold DifferentialGeometry.Tensor0SBundle
    ContinuousLinearMap
open scoped ENNReal NNReal BigOperators Manifold ContDiff

namespace DifferentialGeometry.Analysis.Spectral

open DifferentialGeometry.TensorMetric (riemannianFiberNormSq riemannianFiberNormSq_nonneg
  riemannianFiberNormSq_zero)

open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Analysis.Sobolev
    DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Integral.L2

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
  (linearizedRicciOrderZeroBaseCoeff linearizedRicciOrderZeroCorrectionField ccTensor02Symm
   smoothCcTensorBilinForm_ccTensor02Symm)
open DifferentialGeometry.PDE.DeTurck.RicciLinearization (metricPerturbationPathDomain metricPerturbationPath)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance instCompleteSpaceE_tame : CompleteSpace E :=
  FiniteDimensional.complete ℝ E

open DifferentialGeometry.PDE.DeTurck.RicciLinearization (convexPerturbation)
open Analysis.Parabolic.TensorSpectral

private theorem linearizedRicci_order_zero_curvature_pointwise_tame_bound
    (g₀ : SmoothRiemannianMetric I M) {δ₀ : ℝ} (hδ₀ : δ₀ < 1) (hδ₀half : δ₀ ≤ 1 / 2) :
    ∃ ε : ℝ, 0 ≤ ε ∧
      27 * Real.sqrt (Module.finrank ℝ E) * (1 - δ₀) * ε ≤
        2 * (32 * deTurckTermFibreConst (Module.finrank ℝ E) ^ 3 -
          28 * deTurckTermFibreConst (Module.finrank ℝ E) ^ 2) ∧
    ∃ C : ℕ → ℝ, (∀ i, 0 ≤ C i) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hbound : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P)
          δ)
        (i : ℕ) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x
            ((iteratedCovGrad (I := I) g₀ 2 2 i
              (Analysis.Parabolic.TensorSpectral.linearizedRicciConnectionDifferenceOrder0CoeffField
                  (I := I) (M := M) g₀ g₁
                + (1 / 2 : ℝ) •
                  DifferentialGeometry.Analysis.Parabolic.TensorSpectral.ricciOrderZeroRiemannCoeff
                    (I := I) (M := M) g₀ g₁)).toSection x) ≤
          ε ^ 2 * riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (i + 2)) x
              ((iteratedCovGrad (I := I) g₀ 0 2 (i + 2) P).toSection x)
            + C i * Combinatorics.boundedFactorGridWindow
                (fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
                  ((iteratedCovGrad (I := I) g₀ 0 2 l P).toSection x)) (i + 1) (i + 3) := by
  by_cases hn1 : Module.finrank ℝ E = 1
  · refine ⟨0, le_refl 0, ?_, fun _ => 0, fun _ => le_refl 0, ?_⟩
    · rw [mul_zero]
      rw [de_turck_term_fibre_const_eq_one_of_finrank_eq_one hn1]
      norm_num
    · intro g₁ P htie δ hδ_le hδ0 hbound i x
      have hS :
        Analysis.Parabolic.TensorSpectral.linearizedRicciConnectionDifferenceOrder0CoeffField
            (I := I) (M := M) g₀ g₁
          + (1 / 2 : ℝ) •
            DifferentialGeometry.Analysis.Parabolic.TensorSpectral.ricciOrderZeroRiemannCoeff
              (I := I) (M := M) g₀ g₁ = (0 : SmoothCcTensor g₀ 2 2) := by
        rw [dim1_linearizedRicciConnectionDifferenceOrder0CoeffField_eq_zero (I := I) (M := M) hn1 g₀ g₁,
          dim1_ricciOrderZeroRiemannCoeff_eq_zero (I := I) (M := M) hn1 g₀ g₁]
        rw [smul_zero, add_zero]
      rw [hS]
      rw [DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad_zero_section (I := I) g₀ 2 2 i]
      rw [DifferentialGeometry.Analysis.Sobolev.smoothCcTensor_toSection_zero_apply (I := I) g₀
        (r := 2) (s := 2 + i) x]
      rw [riemannianFiberNormSq_zero (I := I) (M := M) g₀ 2 (2 + i) x]
      rw [show ((0 : ℝ)) ^ 2 = 0 from by norm_num, zero_mul, zero_mul, add_zero]
  · have hn2 : 2 ≤ Module.finrank ℝ E := by
      have h1 : Module.finrank ℝ E ≠ 0 := NeZero.ne _
      omega
    obtain ⟨KC, hKC_nn, hKC⟩ :=
      linearizedRicciConnectionDifferenceOrder0CoeffField_pointwise_tame_bound
      (I := I) (M := M) g₀ hδ₀
    obtain ⟨KR, hKR_nn, hKR⟩ :=
      riemannianFiberNormSq_iteratedCovGrad_decompositionKernelContr_symmSecondCovGrad_topAmplitude_le
      (I := I) (M := M) g₀ hδ₀
    obtain ⟨KA, hKA_nn, hKA⟩ :=
      exists_riemannianFiberNormSq_iteratedCovGrad_ricciOrderZeroAACommCoeffField_window
        (I := I) (M := M) g₀ hδ₀
    obtain ⟨KB, hKB_nn, hKB⟩ :=
      riemannianFiberNormSq_iteratedCovGrad_bgRDiffDecompositionRemainderField_boundedFactorGridWindow_le
      (I := I) (M := M) g₀ hδ₀
    obtain ⟨KM, hKM_nn, hKM⟩ := DifferentialGeometry.Analysis.Spectral.exists_riemannianFiberNormSq_iteratedCovGrad_bound (I := I) (M := M) g₀ 2 2
      ((1 / 2 : ℝ) •
        DifferentialGeometry.Analysis.Parabolic.TensorSpectral.ricciOrderZeroRiemannCoeff
          (I := I) (M := M) g₀ g₀)
    refine ⟨(804 / 125 : ℝ) * (Module.finrank ℝ E : ℝ) * (1 / (1 - δ₀)) ^ 2,
      by positivity,
      background_coefficient_le_deTurckTermFibreConst_polynomial (Module.finrank ℝ E) hn2 hδ₀ hδ₀half
        (by norm_num) (by norm_num),
      fun i => 505 * (KC i + KR i + KA i + KB i + KM i),
      fun i => by
        have h1 := hKC_nn i
        have h2 := hKR_nn i
        have h3 := hKA_nn i
        have h4 := hKB_nn i
        have h5 := hKM_nn i
        positivity, ?_⟩
    intro g₁ P htie δ hδ_le hδ0 hbound i x
    have hQsymm : ∀ (y : M) (v w : TangentSpace I y),
        smoothCcTensorBilinForm (I := I) g₀ (ccTensor02Symm (I := I) (M := M) g₀ P) y v w =
        smoothCcTensorBilinForm (I := I) g₀ (ccTensor02Symm (I := I) (M := M) g₀ P) y w v := by
      intro y v w
      rw [smoothCcTensorBilinForm_ccTensor02Symm (I := I) (M := M) g₀ P y v w,
        smoothCcTensorBilinForm_ccTensor02Symm (I := I) (M := M) g₀ P y w v,
        ccTensorBilinSymm_apply, ccTensorBilinSymm_apply]
      ring
    have htie' : ∀ (y : M) (v w : TangentSpace I y),
        g₁.inner y v w = g₀.inner y v w +
          ccTensorBilinSymm (I := I) g₀ (ccTensor02Symm (I := I) (M := M) g₀ P) y v w := by
      intro y v w
      rw [show ccTensorBilinSymm (I := I) g₀ (ccTensor02Symm (I := I) (M := M) g₀ P) y v w =
          (1 / 2 : ℝ) * (smoothCcTensorBilinForm (I := I) g₀ (ccTensor02Symm (I := I) (M := M) g₀ P)
            y v w
            + smoothCcTensorBilinForm (I := I) g₀ (ccTensor02Symm (I := I) (M := M) g₀ P) y w v)
              from by
        rw [ccTensorBilinSymm_apply]]
      rw [smoothCcTensorBilinForm_ccTensor02Symm (I := I) (M := M) g₀ P y v w,
        smoothCcTensorBilinForm_ccTensor02Symm (I := I) (M := M) g₀ P y w v,
        ccTensorBilinSymm_apply, ccTensorBilinSymm_apply, htie y v w,
        ccTensorBilinSymm_apply]
      ring
    have hhalf := half_ricciOrderZeroRiemannCoeff_difference_eq_residualFieldSum_add_kernelContraction
      (I := I) (M := M) g₀ g₁ (ccTensor02Symm (I := I) (M := M) g₀ P) htie' hQsymm
    have hdec :
      DifferentialGeometry.Analysis.Parabolic.TensorSpectral.linearizedRicciConnectionDifferenceOrder0CoeffField
          (I := I) (M := M) g₀ g₁
        + (1 / 2 : ℝ) •
          DifferentialGeometry.Analysis.Parabolic.TensorSpectral.ricciOrderZeroRiemannCoeff
            (I := I) (M := M) g₀ g₁ =
        (((Analysis.Parabolic.TensorSpectral.linearizedRicciConnectionDifferenceOrder0CoeffField
            (I := I) (M := M) g₀ g₁
          + DifferentialGeometry.Analysis.Parabolic.TensorSpectral.ricciOrderZeroAACommCoeffField
              (I := I) (M := M) g₀ g₁)
          + Analysis.Parabolic.TensorSpectral.backgroundRicciCommutatorDiffDecompositionRemainderField
              (I := I) (M := M) g₀ g₁)
          + DifferentialGeometry.Analysis.Parabolic.TensorSpectral.decompositionKernelContractionField
              (I := I) (M := M) g₀ g₁
              (iteratedCovGrad (I := I) g₀ 0 2 2 (ccTensor02Symm (I := I) (M := M) g₀ P))
              (Equiv.swap (0 : Fin 4) 2) (Equiv.swap (1 : Fin 4) 3)
              (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3) 1)
          + (1 / 2 : ℝ) •
            DifferentialGeometry.Analysis.Parabolic.TensorSpectral.ricciOrderZeroRiemannCoeff
              (I := I) (M := M) g₀ g₀ := by
      have hgoal :
        DifferentialGeometry.Analysis.Parabolic.TensorSpectral.ricciOrderZeroAACommCoeffField
            (I := I) (M := M) g₀ g₁
          + Analysis.Parabolic.TensorSpectral.backgroundRicciCommutatorDiffDecompositionRemainderField
              (I := I) (M := M) g₀ g₁
          + DifferentialGeometry.Analysis.Parabolic.TensorSpectral.decompositionKernelContractionField
              (I := I) (M := M) g₀ g₁
              (iteratedCovGrad (I := I) g₀ 0 2 2 (ccTensor02Symm (I := I) (M := M) g₀ P))
              (Equiv.swap (0 : Fin 4) 2) (Equiv.swap (1 : Fin 4) 3)
              (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3) 1 =
          (1 / 2 : ℝ) •
            DifferentialGeometry.Analysis.Parabolic.TensorSpectral.ricciOrderZeroRiemannCoeff
              (I := I) (M := M) g₀ g₁
          - (1 / 2 : ℝ) •
            DifferentialGeometry.Analysis.Parabolic.TensorSpectral.ricciOrderZeroRiemannCoeff
              (I := I) (M := M) g₀ g₀ := by
        rw [← hhalf]
        rw [smul_sub]
      have hstep :
        (((Analysis.Parabolic.TensorSpectral.linearizedRicciConnectionDifferenceOrder0CoeffField
            (I := I) (M := M) g₀ g₁
          + DifferentialGeometry.Analysis.Parabolic.TensorSpectral.ricciOrderZeroAACommCoeffField
              (I := I) (M := M) g₀ g₁)
          + Analysis.Parabolic.TensorSpectral.backgroundRicciCommutatorDiffDecompositionRemainderField
              (I := I) (M := M) g₀ g₁)
          + DifferentialGeometry.Analysis.Parabolic.TensorSpectral.decompositionKernelContractionField
              (I := I) (M := M) g₀ g₁
              (iteratedCovGrad (I := I) g₀ 0 2 2 (ccTensor02Symm (I := I) (M := M) g₀ P))
              (Equiv.swap (0 : Fin 4) 2) (Equiv.swap (1 : Fin 4) 3)
              (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3) 1)
          =
          Analysis.Parabolic.TensorSpectral.linearizedRicciConnectionDifferenceOrder0CoeffField
            (I := I) (M := M) g₀ g₁
          + ((1 / 2 : ℝ) •
              DifferentialGeometry.Analysis.Parabolic.TensorSpectral.ricciOrderZeroRiemannCoeff
                (I := I) (M := M) g₀ g₁
            - (1 / 2 : ℝ) •
              DifferentialGeometry.Analysis.Parabolic.TensorSpectral.ricciOrderZeroRiemannCoeff
                (I := I) (M := M) g₀ g₀) := by
        rw [show
          (((Analysis.Parabolic.TensorSpectral.linearizedRicciConnectionDifferenceOrder0CoeffField
            (I := I) (M := M) g₀ g₁
          + DifferentialGeometry.Analysis.Parabolic.TensorSpectral.ricciOrderZeroAACommCoeffField
              (I := I) (M := M) g₀ g₁)
          + Analysis.Parabolic.TensorSpectral.backgroundRicciCommutatorDiffDecompositionRemainderField
              (I := I) (M := M) g₀ g₁)
          + DifferentialGeometry.Analysis.Parabolic.TensorSpectral.decompositionKernelContractionField
              (I := I) (M := M) g₀ g₁
              (iteratedCovGrad (I := I) g₀ 0 2 2 (ccTensor02Symm (I := I) (M := M) g₀ P))
              (Equiv.swap (0 : Fin 4) 2) (Equiv.swap (1 : Fin 4) 3)
              (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3) 1)
          =
          Analysis.Parabolic.TensorSpectral.linearizedRicciConnectionDifferenceOrder0CoeffField
            (I := I) (M := M) g₀ g₁
          + (DifferentialGeometry.Analysis.Parabolic.TensorSpectral.ricciOrderZeroAACommCoeffField
              (I := I) (M := M) g₀ g₁
            + Analysis.Parabolic.TensorSpectral.backgroundRicciCommutatorDiffDecompositionRemainderField
              (I := I) (M := M) g₀ g₁
            + DifferentialGeometry.Analysis.Parabolic.TensorSpectral.decompositionKernelContractionField
              (I := I) (M := M) g₀ g₁
              (iteratedCovGrad (I := I) g₀ 0 2 2 (ccTensor02Symm (I := I) (M := M) g₀ P))
              (Equiv.swap (0 : Fin 4) 2) (Equiv.swap (1 : Fin 4) 3)
              (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3) 1) from by abel]
        rw [hgoal]
      rw [hstep]
      abel
    rw [hdec]
    rw [iteratedCovGrad_add (I := I) g₀ 2 2 i, iteratedCovGrad_add (I := I) g₀ 2 2 i,
      iteratedCovGrad_add (I := I) g₀ 2 2 i, iteratedCovGrad_add (I := I) g₀ 2 2 i]
    rw [DifferentialGeometry.Analysis.Sobolev.smoothCcTensor_toSection_add_apply (I := I) (M := M) g₀
        (r := 2) (s := 2 + i),
      DifferentialGeometry.Analysis.Sobolev.smoothCcTensor_toSection_add_apply (I := I) (M := M) g₀
        (r := 2) (s := 2 + i),
      DifferentialGeometry.Analysis.Sobolev.smoothCcTensor_toSection_add_apply (I := I) (M := M) g₀
        (r := 2) (s := 2 + i),
      DifferentialGeometry.Analysis.Sobolev.smoothCcTensor_toSection_add_apply (I := I) (M := M) g₀
        (r := 2) (s := 2 + i)]
    have hb_nn : ∀ l, (0 : ℝ) ≤ riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
        ((iteratedCovGrad (I := I) g₀ 0 2 l P).toSection x) :=
      fun l => riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + l) x _
    have hw_nn : (0 : ℝ) ≤ Combinatorics.boundedFactorGridWindow
        (fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
          ((iteratedCovGrad (I := I) g₀ 0 2 l P).toSection x)) (i + 1) (i + 3) :=
      Combinatorics.boundedFactorGridWindow_nonneg _ hb_nn (i + 1) (i + 3)
    have hw_one : (1 : ℝ) ≤ Combinatorics.boundedFactorGridWindow
        (fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
          ((iteratedCovGrad (I := I) g₀ 0 2 l P).toSection x)) (i + 1) (i + 3) :=
      Combinatorics.one_le_boundedFactorGridWindow _ hb_nn (by omega)
    have hL0b := hKC g₁ P htie hδ_le hδ0 hbound i x
    have hRb := hKR g₁ P htie hδ_le hδ0 hbound i x
    have hAb := hKA g₁ P htie hδ_le hδ0 hbound i x
    have hBb := hKB g₁ P htie hδ_le hδ0 hbound i x
    have hMb : riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x
        ((iteratedCovGrad (I := I) g₀ 2 2 i
          ((1 / 2 : ℝ) •
            DifferentialGeometry.Analysis.Parabolic.TensorSpectral.ricciOrderZeroRiemannCoeff
              (I := I) (M := M) g₀ g₀)).toSection x) ≤
        KM i * Combinatorics.boundedFactorGridWindow
          (fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
            ((iteratedCovGrad (I := I) g₀ 0 2 l P).toSection x)) (i + 1) (i + 3) := by
      refine le_trans (hKM i x) ?_
      nlinarith [hw_one, hKM_nn i]
    set T1 : TensorRSSpace 2 (2 + i) I x := (iteratedCovGrad (I := I) g₀ 2 2 i
      (Analysis.Parabolic.TensorSpectral.linearizedRicciConnectionDifferenceOrder0CoeffField
        (I := I) (M := M) g₀ g₁)).toSection x with hT1_def
    set T2 : TensorRSSpace 2 (2 + i) I x := (iteratedCovGrad (I := I) g₀ 2 2 i
      (DifferentialGeometry.Analysis.Parabolic.TensorSpectral.ricciOrderZeroAACommCoeffField
        (I := I) (M := M) g₀ g₁)).toSection x with hT2_def
    set T3 : TensorRSSpace 2 (2 + i) I x := (iteratedCovGrad (I := I) g₀ 2 2 i
      (Analysis.Parabolic.TensorSpectral.backgroundRicciCommutatorDiffDecompositionRemainderField
        (I := I) (M := M) g₀ g₁)).toSection x with hT3_def
    set T4 : TensorRSSpace 2 (2 + i) I x := (iteratedCovGrad (I := I) g₀ 2 2 i
      (DifferentialGeometry.Analysis.Parabolic.TensorSpectral.decompositionKernelContractionField
        (I := I) (M := M) g₀ g₁
        (iteratedCovGrad (I := I) g₀ 0 2 2 (ccTensor02Symm (I := I) (M := M) g₀ P))
        (Equiv.swap (0 : Fin 4) 2) (Equiv.swap (1 : Fin 4) 3)
        (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3) 1)).toSection x with hT4_def
    set T5 : TensorRSSpace 2 (2 + i) I x := (iteratedCovGrad (I := I) g₀ 2 2 i
      ((1 / 2 : ℝ) •
        DifferentialGeometry.Analysis.Parabolic.TensorSpectral.ricciOrderZeroRiemannCoeff
          (I := I) (M := M) g₀ g₀)).toSection x with hT5_def
    set btop : ℝ := riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (i + 2)) x
      ((iteratedCovGrad (I := I) g₀ 0 2 (i + 2) P).toSection x) with hbtop_def
    set w : ℝ := Combinatorics.boundedFactorGridWindow
      (fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
        ((iteratedCovGrad (I := I) g₀ 0 2 l P).toSection x)) (i + 1) (i + 3) with hw_def
    have hsq_chain : Real.sqrt (riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x
        ((((T1 + T2) + T3) + T4) + T5)) ≤
        Real.sqrt (riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x T1)
        + Real.sqrt (riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x T2)
        + Real.sqrt (riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x T3)
        + Real.sqrt (riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x T4)
        + Real.sqrt (riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x T5) := by
      have h4 := DifferentialGeometry.TensorMetric.sqrt_riemannianFiberNormSq_add_le (I := I) (M := M) g₀ 2 (2 + i) x
        (((T1 + T2) + T3) + T4) T5
      have h3 := DifferentialGeometry.TensorMetric.sqrt_riemannianFiberNormSq_add_le (I := I) (M := M) g₀ 2 (2 + i) x
        ((T1 + T2) + T3) T4
      have h2 := DifferentialGeometry.TensorMetric.sqrt_riemannianFiberNormSq_add_le (I := I) (M := M) g₀ 2 (2 + i) x (T1 + T2) T3
      have h1 := DifferentialGeometry.TensorMetric.sqrt_riemannianFiberNormSq_add_le (I := I) (M := M) g₀ 2 (2 + i) x T1 T2
      linarith [h1, h2, h3, h4]
    have hsp1 : Real.sqrt (riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x T1) ≤
        ((21 / 4 : ℝ) * (Module.finrank ℝ E : ℝ) * (1 / (1 - δ₀)) ^ 2) * Real.sqrt btop
        + Real.sqrt (KC i * w) :=
      DifferentialGeometry.Analysis.sqrt_le_mul_sqrt_add_sqrt_of_le (by positivity) (hb_nn (i + 2)) (hKC_nn i) hw_nn hL0b
    have hsp4 : Real.sqrt (riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x T4) ≤
        ((23 / 20 : ℝ) * (Module.finrank ℝ E : ℝ) * (1 / (1 - δ₀)) ^ 2) * Real.sqrt btop
        + Real.sqrt (KR i * w) :=
      DifferentialGeometry.Analysis.sqrt_le_mul_sqrt_add_sqrt_of_le (by positivity) (hb_nn (i + 2)) (hKR_nn i) hw_nn hRb
    have hsp2 : Real.sqrt (riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x T2) ≤
        Real.sqrt (KA i * w) := Real.sqrt_le_sqrt hAb
    have hsp3 : Real.sqrt (riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x T3) ≤
        Real.sqrt (KB i * w) := Real.sqrt_le_sqrt hBb
    have hsp5 : Real.sqrt (riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x T5) ≤
        Real.sqrt (KM i * w) := Real.sqrt_le_sqrt hMb
    have hTsum : Real.sqrt (riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x
        ((((T1 + T2) + T3) + T4) + T5)) ≤
        (((23 / 20 : ℝ) * (Module.finrank ℝ E : ℝ) * (1 / (1 - δ₀)) ^ 2)
          + ((21 / 4 : ℝ) * (Module.finrank ℝ E : ℝ) * (1 / (1 - δ₀)) ^ 2)) * Real.sqrt btop
        + (Real.sqrt (KC i * w) + Real.sqrt (KR i * w) + Real.sqrt (KA i * w)
          + Real.sqrt (KB i * w) + Real.sqrt (KM i * w)) := by
      have hexp : (((23 / 20 : ℝ) * (Module.finrank ℝ E : ℝ) * (1 / (1 - δ₀)) ^ 2)
          + ((21 / 4 : ℝ) * (Module.finrank ℝ E : ℝ) * (1 / (1 - δ₀)) ^ 2)) * Real.sqrt btop =
          ((23 / 20 : ℝ) * (Module.finrank ℝ E : ℝ) * (1 / (1 - δ₀)) ^ 2) * Real.sqrt btop
          + ((21 / 4 : ℝ) * (Module.finrank ℝ E : ℝ) * (1 / (1 - δ₀)) ^ 2) * Real.sqrt btop := by
        ring
      rw [hexp]
      linarith [hsq_chain, hsp1, hsp2, hsp3, hsp4, hsp5]
    have hfin := DifferentialGeometry.Analysis.five_term_young_bound (hb_nn (i + 2)) hw_nn
      (hKC_nn i) (hKR_nn i) (hKA_nn i) (hKB_nn i) (hKM_nn i)
      (riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 2 (2 + i) x
        ((((T1 + T2) + T3) + T4) + T5)) hTsum
    have hEamp : (((201 : ℝ) / 200) *
        (((23 / 20 : ℝ) * (Module.finrank ℝ E : ℝ) * (1 / (1 - δ₀)) ^ 2)
          + ((21 / 4 : ℝ) * (Module.finrank ℝ E : ℝ) * (1 / (1 - δ₀)) ^ 2))) ^ 2 =
        ((804 / 125 : ℝ) * (Module.finrank ℝ E : ℝ) * (1 / (1 - δ₀)) ^ 2) ^ 2 := by
      ring
    rw [hEamp] at hfin
    exact hfin

private theorem
    linearizedRicciConnectionDifferenceOrder0RiemannHalfComb_perOrder_l2_topTerm_tameEnvelope_highOrder
    (g₀ : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) (hδ₀half : δ₀ ≤ 1 / 2) :
    ∃ K : ℕ → ℝ, (∀ i, 0 ≤ K i) ∧
    ∃ ε : ℝ, 0 ≤ ε ∧
      27 * Real.sqrt (Module.finrank ℝ E) * (1 - δ₀) * ε ≤
        2 * (32 * deTurckTermFibreConst (Module.finrank ℝ E) ^ 3 -
          28 * deTurckTermFibreConst (Module.finrank ℝ E) ^ 2) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀)
        (_hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P) δ)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w),
        (∀ j : ℕ, j ≤ a + 2 → ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ≤ R) →
        ∀ (i : ℕ), a < i →
          ‖iteratedCovGrad (I := I) g₀ 2 2 i
              (Analysis.Parabolic.TensorSpectral.linearizedRicciConnectionDifferenceOrder0CoeffField
                  (I := I) (M := M) g₀ g₁
                + (1 / 2 : ℝ) •
                  DifferentialGeometry.Analysis.Parabolic.TensorSpectral.ricciOrderZeroRiemannCoeff
                    (I := I) (M := M) g₀ g₁)‖ ^ 2 ≤
            K i * (1 + ∑ j ∈ Finset.range (i + 2),
              ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) +
              ε ^ 2 * ‖iteratedCovGrad (I := I) g₀ 0 2 (i + 2) P‖ ^ 2 := by
  classical
  obtain ⟨ε, hε_nn, hε_cap, C, hC_nn, hC⟩ :=
    linearizedRicci_order_zero_curvature_pointwise_tame_bound
      (I := I) (M := M) g₀ hδ₀ hδ₀half
  obtain ⟨Kflat, hKflat_nn, hKflat⟩ :=
    boundedFactorGridWindow_integral_ballUniform_flat_allOrders
      (I := I) (M := M) g₀ a ha_super hR
  refine ⟨fun i => C i * Kflat i, fun i => mul_nonneg (hC_nn i) (hKflat_nn i),
    ε, hε_nn, hε_cap, ?_⟩
  intro g₁ P δ hδ_le hδ htie hPball i hi
  by_cases hM : Nonempty M
  · obtain ⟨x₀⟩ := hM
    have hδ0 : 0 ≤ δ := by
      obtain ⟨v, hv⟩ : ∃ v : TangentSpace I x₀, v ≠ 0 := by
        have : Nontrivial (TangentSpace I x₀) := by
          have hfr : 0 < Module.finrank ℝ (TangentSpace I x₀) := by
            have heq : Module.finrank ℝ (TangentSpace I x₀) = Module.finrank ℝ E := rfl
            rw [heq]; exact Nat.pos_of_ne_zero (NeZero.ne _)
          exact Module.nontrivial_of_finrank_pos hfr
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
    obtain ⟨hWint, hWbound⟩ := hKflat P hPball i
    have hbint : MeasureTheory.Integrable
        (fun x => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (i + 2)) x
          ((iteratedCovGrad (I := I) g₀ 0 2 (i + 2) P).toSection x))
        (riemannianVolumeMeasure (I := I) (M := M) g₀) :=
      DifferentialGeometry.Analysis.Elliptic.integrable_riemannianFiberNormSq_toSection
        (I := I) (M := M) g₀ 0 (2 + (i + 2)) (iteratedCovGrad (I := I) g₀ 0 2 (i + 2) P)
    have hF_int : MeasureTheory.Integrable
        (fun x => ε ^ 2 * riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (i + 2)) x
            ((iteratedCovGrad (I := I) g₀ 0 2 (i + 2) P).toSection x)
          + C i * Combinatorics.boundedFactorGridWindow
              (fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
                ((iteratedCovGrad (I := I) g₀ 0 2 l P).toSection x)) (i + 1) (i + 3))
        (riemannianVolumeMeasure (I := I) (M := M) g₀) :=
      MeasureTheory.Integrable.add (hbint.const_mul (ε ^ 2)) (hWint.const_mul (C i))
    have key := normSq_le_integral_of_pointwise_fiberNormSq_le_rs (I := I) (M := M) g₀ 2 (2 + i)
      (iteratedCovGrad (I := I) g₀ 2 2 i
        (Analysis.Parabolic.TensorSpectral.linearizedRicciConnectionDifferenceOrder0CoeffField
            (I := I) (M := M) g₀ g₁
          + (1 / 2 : ℝ) •
            DifferentialGeometry.Analysis.Parabolic.TensorSpectral.ricciOrderZeroRiemannCoeff
              (I := I) (M := M) g₀ g₁))
      (fun x => ε ^ 2 * riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (i + 2)) x
          ((iteratedCovGrad (I := I) g₀ 0 2 (i + 2) P).toSection x)
        + C i * Combinatorics.boundedFactorGridWindow
            (fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
              ((iteratedCovGrad (I := I) g₀ 0 2 l P).toSection x)) (i + 1) (i + 3))
      hF_int
      (fun x => hC g₁ P htie hδ_le hδ0 hδ i x)
    refine le_trans key ?_
    rw [MeasureTheory.integral_add (hbint.const_mul (ε ^ 2)) (hWint.const_mul (C i)),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
    have hPtop : (∫ x, riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (i + 2)) x
        ((iteratedCovGrad (I := I) g₀ 0 2 (i + 2) P).toSection x)
        ∂(riemannianVolumeMeasure (I := I) (M := M) g₀)) =
        ‖iteratedCovGrad (I := I) g₀ 0 2 (i + 2) P‖ ^ 2 := by
      rw [SmoothCcTensor.norm_def (I := I) (M := M) (iteratedCovGrad (I := I) g₀ 0 2 (i + 2) P),
        tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs (I := I) (M := M) g₀ 0
          (2 + (i + 2)) (iteratedCovGrad (I := I) g₀ 0 2 (i + 2) P)]
    rw [hPtop]
    have h2 : C i * (∫ x, Combinatorics.boundedFactorGridWindow
        (fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
          ((iteratedCovGrad (I := I) g₀ 0 2 l P).toSection x)) (i + 1) (i + 3)
        ∂(riemannianVolumeMeasure (I := I) (M := M) g₀)) ≤
        (C i * Kflat i) * (1 + ∑ j ∈ Finset.range (i + 2),
          ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) := by
      calc C i * (∫ x, Combinatorics.boundedFactorGridWindow
            (fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
              ((iteratedCovGrad (I := I) g₀ 0 2 l P).toSection x)) (i + 1) (i + 3)
            ∂(riemannianVolumeMeasure (I := I) (M := M) g₀))
          ≤ C i * (Kflat i * (1 + ∑ j ∈ Finset.range (i + 2),
              ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left hWbound (hC_nn i)
        _ = (C i * Kflat i) * (1 + ∑ j ∈ Finset.range (i + 2),
              ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) := by ring
    linarith
  · have hM' : IsEmpty M := not_nonempty_iff.mp hM
    have hz : ‖iteratedCovGrad (I := I) g₀ 2 2 i
        (Analysis.Parabolic.TensorSpectral.linearizedRicciConnectionDifferenceOrder0CoeffField
            (I := I) (M := M) g₀ g₁
          + (1 / 2 : ℝ) •
            DifferentialGeometry.Analysis.Parabolic.TensorSpectral.ricciOrderZeroRiemannCoeff
              (I := I) (M := M) g₀ g₁)‖ = 0 := by
      rw [SmoothCcTensor.norm_def, tensorL2Norm_def, tensorL2Inner,
        MeasureTheory.integral_of_isEmpty, Real.sqrt_zero]
    rw [hz]
    have hwin_nn : (0 : ℝ) ≤ ∑ j ∈ Finset.range (i + 2),
        ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2 :=
      Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have hK_nn : (0 : ℝ) ≤ C i * Kflat i := mul_nonneg (hC_nn i) (hKflat_nn i)
    have h1 : (0 : ℝ) ≤ (C i * Kflat i) * (1 + ∑ j ∈ Finset.range (i + 2),
        ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) :=
      mul_nonneg hK_nn (by linarith)
    have h2 : (0 : ℝ) ≤ ε ^ 2 * ‖iteratedCovGrad (I := I) g₀ 0 2 (i + 2) P‖ ^ 2 :=
      mul_nonneg (sq_nonneg ε) (sq_nonneg _)
    nlinarith

theorem linearizedRicciOrderZeroCorrectionField_path_tame_bound_of_high_order
    (g₀ : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) (hδ₀half : δ₀ ≤ 1 / 2) :
    ∃ K : ℕ → ℝ, (∀ i, 0 ≤ K i) ∧
    ∃ ε : ℝ, 0 ≤ ε ∧
      27 * Real.sqrt (Module.finrank ℝ E) * (1 - δ₀) * ε ≤
        2 * (32 * deTurckTermFibreConst (Module.finrank ℝ E) ^ 3 -
          28 * deTurckTermFibreConst (Module.finrank ℝ E) ^ 2) ∧
      ∀ (T T' : SmoothCcTensor g₀ 0 2)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀)
        (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
        {δ' : ℝ} (_hδ'_le : δ' ≤ δ₀)
        (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ'),
        (∀ j : ℕ, j ≤ a + 2 → ‖iteratedCovGrad (I := I) g₀ 0 2 j T‖ ≤ R) →
        (∀ j : ℕ, j ≤ a + 2 → ‖iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ≤ R) →
        ∀ (i : ℕ), a < i → ∀ (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 →
          ‖iteratedCovGrad (I := I) g₀ 2 2 i
              (Analysis.Parabolic.TensorSpectral.linearizedRicciConnectionDifferenceOrder0Coeff
                  (I := I) g₀ T T' hδ hδ' s
                - linearizedRicciOrderZeroBaseCoeff (I := I) g₀ T T' hδ hδ' s
                + (3 / 2 : ℝ) •
                  DifferentialGeometry.Analysis.Parabolic.TensorSpectral.ricciOrderZeroRiemannCoeff
                    (I := I) (M := M) g₀ (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
                - DifferentialGeometry.Analysis.Parabolic.TensorSpectral.ricciOrderZeroCurvCoeff
                    (I := I) (M := M) g₀ (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s))‖ ^ 2 ≤
            K i * (1 + ∑ j ∈ Finset.range (i + 2),
              (‖iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2 +
                ‖iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ^ 2)) +
              ε ^ 2 * (‖iteratedCovGrad (I := I) g₀ 0 2 (i + 2) T‖ ^ 2 +
                ‖iteratedCovGrad (I := I) g₀ 0 2 (i + 2) T'‖ ^ 2) := by
  classical
  obtain ⟨K, hK_nn, ε, hε_nn, hε_cap, hK⟩ :=
    linearizedRicciConnectionDifferenceOrder0RiemannHalfComb_perOrder_l2_topTerm_tameEnvelope_highOrder
      (I := I) (M := M) g₀ a ha_super hR hδ₀ hδ₀half
  refine ⟨K, hK_nn, ε, hε_nn, hε_cap, ?_⟩
  intro T T' δ hδ_le hδ δ' hδ'_le hδ' hTball hT'ball i hi s hs
  obtain ⟨htie, hδP_le, hδP, hPball⟩ :=
    DifferentialGeometry.PDE.DeTurck.RicciLinearization.metricPerturbationPath_bounds
      hδ₀ hδ_le hδ'_le hδ hδ' hTball hT'ball hs
  have hwin_ineq :=
    DifferentialGeometry.PDE.DeTurck.RicciLinearization.iteratedCovGrad_convexPerturbation_norm_sq_le
      g₀ T T' hs
  rw
    [Analysis.Parabolic.TensorSpectral.correctionTerm0Combination_eq_order0_add_halfRiemann
    (I := I) (M := M) g₀ T T' hδ hδ' s]
  have hmain := hK (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
    (convexPerturbation (I := I) g₀ T T' s) hδP_le hδP htie hPball i hi
  have hwinsum : ∑ j ∈ Finset.range (i + 2),
      ‖iteratedCovGrad (I := I) g₀ 0 2 j (convexPerturbation (I := I) g₀ T T' s)‖ ^ 2 ≤
      ∑ j ∈ Finset.range (i + 2),
        (‖iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2 +
          ‖iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ^ 2) :=
    Finset.sum_le_sum (fun j _ => hwin_ineq j)
  have h1 : K i * (1 + ∑ j ∈ Finset.range (i + 2),
      ‖iteratedCovGrad (I := I) g₀ 0 2 j (convexPerturbation (I := I) g₀ T T' s)‖ ^ 2) ≤
      K i * (1 + ∑ j ∈ Finset.range (i + 2),
        (‖iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2 +
          ‖iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ^ 2)) :=
    mul_le_mul_of_nonneg_left (by linarith) (hK_nn i)
  have h2 : ε ^ 2 * ‖iteratedCovGrad (I := I) g₀ 0 2 (i + 2)
        (convexPerturbation (I := I) g₀ T T' s)‖ ^ 2 ≤
      ε ^ 2 * (‖iteratedCovGrad (I := I) g₀ 0 2 (i + 2) T‖ ^ 2 +
        ‖iteratedCovGrad (I := I) g₀ 0 2 (i + 2) T'‖ ^ 2) :=
    mul_le_mul_of_nonneg_left (hwin_ineq (i + 2)) (sq_nonneg ε)
  linarith

theorem linearizedRicciOrderZeroCorrectionField_allOrder_tameEnvelope_interface
    (g₀ : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) (hδ₀half : δ₀ ≤ 1 / 2) :
    ∃ K : ℕ → ℝ, (∀ i, 0 ≤ K i) ∧
    ∃ ε : ℝ, 0 ≤ ε ∧
      27 * Real.sqrt (Module.finrank ℝ E) * (1 - δ₀) * ε ≤
        2 * (32 * deTurckTermFibreConst (Module.finrank ℝ E) ^ 3 -
          28 * deTurckTermFibreConst (Module.finrank ℝ E) ^ 2) ∧
      ∀ (T T' : SmoothCcTensor g₀ 0 2)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀)
        (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
        {δ' : ℝ} (_hδ'_le : δ' ≤ δ₀)
        (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ'),
        (∀ j : ℕ, j ≤ a + 2 → ‖iteratedCovGrad (I := I) g₀ 0 2 j T‖ ≤ R) →
        (∀ j : ℕ, j ≤ a + 2 → ‖iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ≤ R) →
        ∀ (i : ℕ), ∀ (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 →
          ‖iteratedCovGrad (I := I) g₀ 2 2 i
              (linearizedRicciOrderZeroCorrectionField (I := I) g₀ T T' hδ hδ' s
                + (3 / 2 : ℝ) •
                  DifferentialGeometry.Analysis.Parabolic.TensorSpectral.ricciOrderZeroRiemannCoeff
                    (I := I) (M := M) g₀ (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
                - DifferentialGeometry.Analysis.Parabolic.TensorSpectral.ricciOrderZeroCurvCoeff
                    (I := I) (M := M) g₀ (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s))‖ ^ 2 ≤
            K i * (1 + ∑ j ∈ Finset.range (i + 2),
              (‖iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2 +
                ‖iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ^ 2)) +
              ε ^ 2 * (‖iteratedCovGrad (I := I) g₀ 0 2 (i + 2) T‖ ^ 2 +
                ‖iteratedCovGrad (I := I) g₀ 0 2 (i + 2) T'‖ ^ 2) := by
  classical
  obtain ⟨Kle, hKle_nn, hKle⟩ :=
    Analysis.Parabolic.TensorSpectral.exists_correctionTerm0Field_metricPerturbationPath_jetL2_tameEnvelope
      (I := I) (M := M) g₀ a ha_super hR hδ₀
  obtain ⟨Kgt, hKgt_nn, ε, hε_nn, hε_cap, hKgt⟩ :=
    linearizedRicciOrderZeroCorrectionField_path_tame_bound_of_high_order
      (I := I) (M := M) g₀ a ha_super hR hδ₀ hδ₀half
  refine ⟨fun i => Kle i + Kgt i, fun i => add_nonneg (hKle_nn i) (hKgt_nn i),
    ε, hε_nn, hε_cap, ?_⟩
  intro T T' δ hδ_le hδ δ' hδ'_le hδ' hTball hT'ball i s hs
  rw [linearizedRicciOrderZeroCorrectionField]
  have hwin_nn : (0 : ℝ) ≤ ∑ j ∈ Finset.range (i + 2),
      (‖iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2 +
        ‖iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ^ 2) :=
    Finset.sum_nonneg fun j _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
  have htop_nn : (0 : ℝ) ≤ ‖iteratedCovGrad (I := I) g₀ 0 2 (i + 2) T‖ ^ 2 +
      ‖iteratedCovGrad (I := I) g₀ 0 2 (i + 2) T'‖ ^ 2 :=
    add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hdist : (Kle i + Kgt i) * (1 + ∑ j ∈ Finset.range (i + 2),
      (‖iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2 +
        ‖iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ^ 2)) =
      Kle i * (1 + ∑ j ∈ Finset.range (i + 2),
        (‖iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2 +
          ‖iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ^ 2)) +
      Kgt i * (1 + ∑ j ∈ Finset.range (i + 2),
        (‖iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2 +
          ‖iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ^ 2)) := add_mul _ _ _
  rcases le_or_gt i a with hia | hia
  · have hb := hKle T T' hδ_le hδ hδ'_le hδ' hTball hT'ball i hia s hs
    have h1 : (0 : ℝ) ≤ Kgt i * (1 + ∑ j ∈ Finset.range (i + 2),
        (‖iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2 +
          ‖iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ^ 2)) :=
      mul_nonneg (hKgt_nn i) (by linarith)
    have h2 : (0 : ℝ) ≤ ε ^ 2 * (‖iteratedCovGrad (I := I) g₀ 0 2 (i + 2) T‖ ^ 2 +
        ‖iteratedCovGrad (I := I) g₀ 0 2 (i + 2) T'‖ ^ 2) :=
      mul_nonneg (sq_nonneg ε) htop_nn
    linarith
  · have hb := hKgt T T' hδ_le hδ hδ'_le hδ' hTball hT'ball i hia s hs
    have h1 : (0 : ℝ) ≤ Kle i * (1 + ∑ j ∈ Finset.range (i + 2),
        (‖iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2 +
          ‖iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ^ 2)) :=
      mul_nonneg (hKle_nn i) (by linarith)
    linarith

theorem exists_riemannPalatini_curvatureDecomposition_with_bounds
    (g₀ : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) (hδ₀_half : δ₀ ≤ 1 / 2) :
    ∃ Λra : ℝ, 0 ≤ Λra ∧ ∃ Kra : ℕ → ℝ, (∀ i, 0 ≤ Kra i) ∧
      ∀ (T : SmoothCcTensor g₀ 0 2)
        (_hTsymm : ∀ (x : M) (v w : TangentSpace I x),
          smoothCcTensorBilinForm (I := I) g₀ T x v w = smoothCcTensorBilinForm (I := I) g₀ T x w v)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀)
        (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
        (hδZ : metricCauchySchwarzBound (I := I) (M := M) g₀
          (ccTensorBilinSymm (I := I) g₀ (0 : SmoothCcTensor g₀ 0 2)) δ),
        (∀ j : ℕ, j ≤ a + 2 → ‖iteratedCovGrad (I := I) g₀ 0 2 j T‖ ≤ R) →
        ∃ (C0ra : ℝ → SmoothCcTensor g₀ 2 2) (C2ra : ℝ → SmoothCcTensor g₀ 4 2),
          JointlySmoothCcTensorFamily g₀ 2 2 (metricPerturbationPathDomain δ δ) C0ra ∧
          JointlySmoothCcTensorFamily g₀ 4 2 (metricPerturbationPathDomain δ δ) C2ra ∧
          (∀ s ∈ Set.Icc (0 : ℝ) 1,
            operatorFieldApply (I := I) (M := M) g₀ 2 2
                (DifferentialGeometry.Analysis.Parabolic.TensorSpectral.ricciOrderZeroRiemannCoeff
                  (I := I) (M := M) g₀ (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s))
                (iteratedCovGrad (I := I) g₀ 0 2 0 T) =
              operatorFieldApply (I := I) (M := M) g₀ 2 2 (C0ra s)
                  (iteratedCovGrad (I := I) g₀ 0 2 0 T) +
                operatorFieldApply (I := I) (M := M) g₀ 4 2 (C2ra s)
                  (iteratedCovGrad (I := I) g₀ 0 2 2 T)) ∧
          (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x : M,
            riemannianFiberNormSq (I := I) (M := M) g₀ 2 2 x ((C0ra s).toSection x) ≤
              Λra ^ 2) ∧
          (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x : M,
            riemannianFiberNormSq (I := I) (M := M) g₀ 2 2 x
              ((DifferentialGeometry.Analysis.Parabolic.TensorSpectral.ricciOrderZeroRiemannCoeff
                (I := I) (M := M) g₀
                (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s)).toSection x) ≤ Λra ^ 2) ∧
          (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x : M,
            riemannianFiberNormSq (I := I) (M := M) g₀ 4 2 x ((C2ra s).toSection x) ≤
              (max (8 * deTurckTermFibreConst (Module.finrank ℝ E) * (δ / (1 - δ))) 0) ^ 2) ∧
          (∀ i : ℕ, ∀ s ∈ Set.Icc (0 : ℝ) 1,
            ‖iteratedCovGrad (I := I) g₀ 2 2 i (C0ra s)‖ ^ 2 ≤
              Kra i * (1 + ∑ j ∈ Finset.range (i + 2),
                ‖iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2)) ∧
          (∀ i : ℕ, ∀ s ∈ Set.Icc (0 : ℝ) 1,
            ‖iteratedCovGrad (I := I) g₀ 4 2 i (C2ra s)‖ ^ 2 ≤
              Kra i * (1 + ∑ j ∈ Finset.range (i + 2),
                ‖iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2)) :=
  by
    classical
    obtain ⟨Λid, hΛid_nn, Kid, hKid_nn, qA, qB, hqAB, hID⟩ :=
      Analysis.Parabolic.TensorSpectral.exists_riemannPalatini_decomposition_identity_with_bounds
        (I := I) (M := M) g₀ a ha_super hR hδ₀
    obtain ⟨Λrm, hΛrm_nn, hRm⟩ :=
      exists_ricciOrderZeroRiemannCoeff_metricPerturbationPath_riemannianFiberNormSq_ballUniform_sq
        (I := I) (M := M) g₀ a ha_super hR hδ₀
    obtain ⟨Kwin, hKwin_nn, hWin⟩ :=
      Analysis.Parabolic.TensorSpectral.exists_riemannPalatiniDecompositionC2Family_l2JetWindow
        (I := I) (M := M) g₀ a ha_super hR hδ₀ qA qB hqAB
    have hsum_nn : (0 : ℝ) ≤ Λid ^ 2 + Λrm ^ 2 := by positivity
    refine ⟨Real.sqrt (Λid ^ 2 + Λrm ^ 2), Real.sqrt_nonneg _,
      fun i => Kid i + Kwin i,
      fun i => by
        have h1 := hKid_nn i
        have h2 := hKwin_nn i
        linarith, ?_⟩
    intro T hTsymm δ hδ_le hδ hδZ hTjets
    have hδ_lt : δ < 1 := lt_of_le_of_lt hδ_le hδ₀
    have hδ_half : δ ≤ 1 / 2 := hδ_le.trans hδ₀_half
    obtain ⟨C0ra, hjC0, hidRA, hsupC0, henvC0⟩ := hID T hTsymm hδ_le hδ hδZ hTjets
    obtain ⟨-, henvC2⟩ := hWin T hδ_le hδ_half hδ hδZ hTjets
    refine ⟨C0ra,
      fun s => (2 : ℝ) •
        DifferentialGeometry.Analysis.Parabolic.TensorSpectral.riemannPalatiniDecompositionC2Family
          (I := I) (M := M) g₀ T hδ hδZ qA qB s,
      hjC0,
      JointlySmoothCcTensorFamily.smul g₀ (2 : ℝ)
        (Analysis.Parabolic.TensorSpectral.riemannPalatiniDecompositionC2Family_covariantJetJointSmoothness
          (I := I) (M := M) g₀ T hδ hδZ qA qB),
      hidRA, ?_, ?_,
      Analysis.Parabolic.TensorSpectral.riemannPalatiniDecompositionC2Family_riemannianFiberNormSq_le
        (I := I) (M := M) g₀ T hδ_lt hδ_half hδ hδZ qA qB hqAB,
      ?_, ?_⟩
    · intro s hs x
      have h := hsupC0 s hs x
      have h2 := sq_nonneg Λrm
      rw [Real.sq_sqrt hsum_nn]
      linarith
    · intro s hs x
      have h := hRm T hδ_le hδ hδZ hTjets s hs x
      have h1 := sq_nonneg Λid
      rw [Real.sq_sqrt hsum_nn]
      linarith
    · intro i s hs
      try dsimp only
      have h := henvC0 i s hs
      have hX : (0 : ℝ) ≤ 1 + ∑ j ∈ Finset.range (i + 2),
          ‖iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2 := by positivity
      nlinarith [mul_nonneg (hKwin_nn i) hX]
    · intro i s hs
      try dsimp only
      have h := henvC2 i s hs
      have hX : (0 : ℝ) ≤ 1 + ∑ j ∈ Finset.range (i + 2),
          ‖iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2 := by positivity
      nlinarith [mul_nonneg (hKid_nn i) hX]

end DifferentialGeometry.Analysis.Spectral

end
