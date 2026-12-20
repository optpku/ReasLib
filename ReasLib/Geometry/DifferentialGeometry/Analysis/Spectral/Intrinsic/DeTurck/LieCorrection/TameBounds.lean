/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.LieCorrection.Zero.FiberOperators
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Metric.TraceComposition
import ReasLib.Analysis.Normed.ContinuousMultilinearMap
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.TensorHilbert.DeTurckLie.FirstOrderTerm.BackgroundCoefficientBounds
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.TensorHilbert.OperatorField.TameProduct
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.Remainder.Defs
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Permutation.FiberNorm
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.MoserTameProduct
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.GagliardoNirenberg.ProductTwoTerm
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.OperatorField.Bounds.FiberNormJets
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Iterated.Linear
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Parametric.JointSmoothness
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.UniformChartBounds.FiberNorm.UniformBound
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.UniformChartBounds.FiberNorm.RawComponentBound
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.Chart.RawComponentIdentification
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.Chart.RicciRHSRealizeJet
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.RHS.ChartComponentIdentity
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.CurvatureCoefficientField
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.OperatorField.Bounds.ApplicationJets
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.Linearization
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.RHS.Realization.Section
import ReasLib.Geometry.DifferentialGeometry.Analysis.Parabolic.RicciLinearization.CovariantJetDecomposition.OperatorField.Application
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Parametric.PathIntegralFibreNorm
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.TensorHilbert.CovariantJet.Naturality
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.TensorHilbert.RicciDeTurck.Remainder.Coefficient.L2JetMoser
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.PrincipalCoefficientBackgroundJetBounds
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.Embedding.Tensor.ContinuousRealization
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.LieHigherOrderCoefficientField
import ReasLib.Geometry.DifferentialGeometry.Analysis.Parabolic.RicciLinearization.MetricPerturbationPath.ChartLieDerivative
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.LieCoefficientApplication
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.LieCorrection.ChartComponents
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.TensorHilbert.DeTurckLie.Coefficient.L2JetBound
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.TensorHilbert.DeTurckLie.FirstOrderTerm.L2JetBound
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.TensorHilbert.DeTurckLie.SecondOrderTerm.L2JetBound
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Jet.Bounds.IteratedCovariantDerivative
import ReasLib.Geometry.DifferentialGeometry.Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.TameEstimates
open DifferentialGeometry.Analysis.Spectral (pureTrace pureTrace_eq_trace_fullRaised
  pureTrace_self_covGrad_eq_zero reindexedPureTrace)

open DifferentialGeometry.Analysis.Sobolev (metricConnectionDifferenceLoweredCoefficient
  metricConnectionDifferenceLoweredCoefficient_fiber metricConnectionDifferenceLoweredCoefficient_jetL2_ballUniform)
open DifferentialGeometry.TensorMetric
  (riemannianFiberNormSq riemannianFiberNormSq_add_le riemannianFiberNormSq_nonneg riemannianFiberNormSq_zero)

noncomputable section

open MeasureTheory Set Filter Topology Bundle Manifold ContinuousLinearMap
open DifferentialGeometry.Tensor0SBundle
open scoped ENNReal NNReal BigOperators Manifold ContDiff

namespace DifferentialGeometry.Analysis.Spectral

open LieCorrectionZeroFiberOperators
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Analysis.Spectral.DeTurck
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Connection.Realization
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.DeTurck (deTurckVF)
open DifferentialGeometry.PDE.DeTurck.RicciLinearization
open DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

omit [SigmaCompactSpace M] in
private lemma lieCorrectionZero_iteratedCovGrad_succ_cometricDT_zero (g₀ : SmoothRiemannianMetric I M) (s m : ℕ) :
    iteratedCovGrad (I := I) g₀ (s + 2) s (m + 1)
      (pureTrace g₀ g₀ s) = 0 := by
  induction m with
  | zero =>
      rw [iteratedCovGrad_succ, iteratedCovGrad_zero]
      exact pureTrace_self_covGrad_eq_zero g₀ s
  | succ m' ih =>
      rw [iteratedCovGrad_succ, ih, DifferentialGeometry.Analysis.Parabolic.TensorSpectral.covGrad_zero]

theorem lieCorrectionZero_pureDoubleTrace_bounds (g₀ : SmoothRiemannianMetric I M) (s : ℕ) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ (Λ : ℝ) (F : ℕ → ℝ), 0 ≤ Λ ∧ (∀ i, 0 ≤ F i) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P) δ),
        (∀ j : ℕ, j ≤ a + 2 → ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ≤ R) →
        (∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ (s + 2) s x
            ((pureTrace g₀ g₁ s).toSection x) ≤ Λ) ∧
        (∀ i : ℕ, i ≤ a →
          ∑ q ∈ Finset.range (i + 1),
            ‖iteratedCovGrad (I := I) g₀ (s + 2) s q
              (pureTrace g₀ g₁ s)‖ ^ 2 ≤ F i) := by
  classical
  obtain ⟨Λsf, Fsf, hΛsf_nn, hFsf_nn, hsf⟩ :=
    _root_.DifferentialGeometry.Analysis.Sobolev.lieFirstOrder_sharpFlat_bounds (I := I) (M := M) g₀ a ha_super hR hδ₀
  obtain ⟨c0, hc0_nn, hc0⟩ := CurvatureCoefficientDifferenceJetTower.exists_backgroundJet_riemannianFiberNormSq_bound (I := I) (M := M) g₀ (s + 2) s
    (pureTrace g₀ g₀ s)
  set fr : ℝ := (Module.finrank ℝ E : ℝ) with hfr_def
  have hfr_nn : 0 ≤ fr := Nat.cast_nonneg _
  have hfrpow_nn : 0 ≤ fr ^ (s + 1) := by positivity
  refine ⟨c0 0 * (fr ^ (s + 1) * Λsf),
    fun i => ∑ q ∈ Finset.range (i + 1),
      diagonalGridGrowthFactor (E := E) q * (c0 0 * (((q : ℝ) + 1) * (fr ^ (s + 1) * Fsf i))),
    mul_nonneg (hc0_nn 0) (mul_nonneg hfrpow_nn hΛsf_nn),
    fun i => Finset.sum_nonneg fun q _ => mul_nonneg (diagonalGridGrowthFactor_nonneg (E := E) q)
      (mul_nonneg (hc0_nn 0) (mul_nonneg (by positivity)
        (mul_nonneg hfrpow_nn (hFsf_nn i)))), ?_⟩
  intro g₁ P htie δ hδ_le hδ0 hδ hPball
  obtain ⟨hsfsup, hsfsum⟩ := hsf g₁ P htie hδ_le hδ0 hδ hPball
  have hid := pureTrace_eq_trace_fullRaised g₀ g₁ s
  set W : SmoothCcTensor g₀ (s + 2) (s + 2) :=
    slotInsertEndoCc (I := I) (M := M) g₀ (s + 1)
      (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₁) with hW_def
  have hWpt : ∀ (l : ℕ) (x : M),
      riemannianFiberNormSq (I := I) (M := M) g₀ (s + 2) ((s + 2) + l) x
        ((iteratedCovGrad (I := I) g₀ (s + 2) (s + 2) l W).toSection x) ≤
      fr ^ (s + 1) * riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + l) x
        ((iteratedCovGrad (I := I) g₀ 1 1 l (sharpFlatEndoCc (I := I) g₀ g₁)).toSection x) := by
    intro l x
    have h := riemannianFiberNormSq_iteratedCovGrad_slotInsertEndoCc_le_endo (I := I) (M := M) g₀ (s + 1)
      (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₁) l x
    rw [← hfr_def] at h
    rw [sharpFlatEndoCc_eq_slotInsert g₀ g₁]
    exact h
  have hWsup : ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g₀ (s + 2) (s + 2) x (W.toSection x) ≤
      fr ^ (s + 1) * Λsf := by
    intro x
    have h := hWpt 0 x
    simp only [iteratedCovGrad_zero] at h
    refine le_trans h ?_
    exact mul_le_mul_of_nonneg_left (hsfsup x) hfrpow_nn
  have hWsum : ∀ i : ℕ, i ≤ a → ∀ l : ℕ, l ≤ i →
      ‖iteratedCovGrad (I := I) g₀ (s + 2) (s + 2) l W‖ ^ 2 ≤ fr ^ (s + 1) * Fsf i := by
    intro i hi l hl
    have h1 : ‖iteratedCovGrad (I := I) g₀ (s + 2) (s + 2) l W‖ ^ 2 ≤
        fr ^ (s + 1) * ‖iteratedCovGrad (I := I) g₀ 1 1 l (sharpFlatEndoCc (I := I) g₀ g₁)‖ ^ 2 :=
      norm_sq_le_of_riemannianFiberNormSq_le g₀ _ _ (hWpt l)
    refine le_trans h1 (mul_le_mul_of_nonneg_left ?_ hfrpow_nn)
    have hsingle : ‖iteratedCovGrad (I := I) g₀ 1 1 l (sharpFlatEndoCc (I := I) g₀ g₁)‖ ^ 2 ≤
        ∑ q ∈ Finset.range (i + 1),
          ‖iteratedCovGrad (I := I) g₀ 1 1 q (sharpFlatEndoCc (I := I) g₀ g₁)‖ ^ 2 :=
      Finset.single_le_sum (f := fun q =>
        ‖iteratedCovGrad (I := I) g₀ 1 1 q (sharpFlatEndoCc (I := I) g₀ g₁)‖ ^ 2)
        (fun q _ => sq_nonneg _) (Finset.mem_range.mpr (by omega))
    exact le_trans hsingle (hsfsum i hi)
  have hpt : ∀ (q : ℕ) (x : M),
      riemannianFiberNormSq (I := I) (M := M) g₀ (s + 2) (s + q) x
        ((iteratedCovGrad (I := I) g₀ (s + 2) s q
          (pureTrace g₀ g₁ s)).toSection x) ≤
      diagonalGridGrowthFactor (E := E) q * (c0 0 *
        ∑ l ∈ Finset.range (q + 1),
          riemannianFiberNormSq (I := I) (M := M) g₀ (s + 2) ((s + 2) + l) x
            ((iteratedCovGrad (I := I) g₀ (s + 2) (s + 2) l W).toSection x)) := by
    intro q x
    rw [hid]
    refine le_trans
      (riemannianFiberNormSq_iteratedCovGrad_comp_diagonalProductGrid_le
      (I := I) (M := M) g₀ q (s + 2) (s + 2) s
      (pureTrace g₀ g₀ s) W x) ?_
    refine mul_le_mul_of_nonneg_left ?_ (diagonalGridGrowthFactor_nonneg (E := E) q)
    have hzero : ∀ i' ∈ Finset.range (q + 1), i' ≠ 0 →
        riemannianFiberNormSq (I := I) (M := M) g₀ (s + 2) (s + i') x
            ((iteratedCovGrad (I := I) g₀ (s + 2) s i'
              (pureTrace g₀ g₀ s)).toSection x) *
          ∑ l ∈ Finset.range (q + 1 - i'),
            riemannianFiberNormSq (I := I) (M := M) g₀ (s + 2) ((s + 2) + l) x
              ((iteratedCovGrad (I := I) g₀ (s + 2) (s + 2) l W).toSection x) = 0 := by
      intro i' _ hi'0
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi'0
      rw [lieCorrectionZero_iteratedCovGrad_succ_cometricDT_zero (I := I) (M := M) g₀ s m]
      rw [show ((0 : SmoothCcTensor g₀ (s + 2) (s + (m + 1))).toSection x) =
          (0 : TensorRSSpace (s + 2) (s + (m + 1)) I x) from by
        rw [SmoothCcTensor.toSection_zero]; rfl]
      rw [riemannianFiberNormSq_zero (I := I) (M := M) g₀ (s + 2) (s + (m + 1)) x]
      rw [zero_mul]
    have hsum_eq : (∑ i' ∈ Finset.range (q + 1),
        riemannianFiberNormSq (I := I) (M := M) g₀ (s + 2) (s + i') x
            ((iteratedCovGrad (I := I) g₀ (s + 2) s i'
              (pureTrace g₀ g₀ s)).toSection x) *
          ∑ l ∈ Finset.range (q + 1 - i'),
            riemannianFiberNormSq (I := I) (M := M) g₀ (s + 2) ((s + 2) + l) x
              ((iteratedCovGrad (I := I) g₀ (s + 2) (s + 2) l W).toSection x)) =
        riemannianFiberNormSq (I := I) (M := M) g₀ (s + 2) (s + 0) x
            ((iteratedCovGrad (I := I) g₀ (s + 2) s 0
              (pureTrace g₀ g₀ s)).toSection x) *
          ∑ l ∈ Finset.range (q + 1 - 0),
            riemannianFiberNormSq (I := I) (M := M) g₀ (s + 2) ((s + 2) + l) x
              ((iteratedCovGrad (I := I) g₀ (s + 2) (s + 2) l W).toSection x) := by
      refine Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by omega)) ?_
      intro i' hi' hi'0
      exact hzero i' hi' hi'0
    rw [hsum_eq]
    have hsum_nn : 0 ≤ ∑ l ∈ Finset.range (q + 1 - 0),
        riemannianFiberNormSq (I := I) (M := M) g₀ (s + 2) ((s + 2) + l) x
          ((iteratedCovGrad (I := I) g₀ (s + 2) (s + 2) l W).toSection x) :=
      Finset.sum_nonneg fun l _ =>
        riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ (s + 2) ((s + 2) + l) x _
    exact mul_le_mul_of_nonneg_right (hc0 0 x) hsum_nn
  refine ⟨?_, ?_⟩
  · intro x
    have h := hpt 0 x
    simp only [iteratedCovGrad_zero] at h
    have h2 : (∑ l ∈ Finset.range (0 + 1),
        riemannianFiberNormSq (I := I) (M := M) g₀ (s + 2) ((s + 2) + l) x
          ((iteratedCovGrad (I := I) g₀ (s + 2) (s + 2) l W).toSection x)) =
        riemannianFiberNormSq (I := I) (M := M) g₀ (s + 2) ((s + 2) + 0) x
          ((iteratedCovGrad (I := I) g₀ (s + 2) (s + 2) 0 W).toSection x) := by
      rw [Finset.sum_range_one]
    rw [h2] at h
    simp only [iteratedCovGrad_zero] at h
    have h3 : riemannianFiberNormSq (I := I) (M := M) g₀ (s + 2) (s + 2) x (W.toSection x) ≤
        fr ^ (s + 1) * Λsf := hWsup x
    have happ : diagonalGridGrowthFactor (E := E) 0 = 1 := by
      rw [diagonalGridGrowthFactor, pow_zero]
    calc riemannianFiberNormSq (I := I) (M := M) g₀ (s + 2) s x
          ((pureTrace g₀ g₁ s).toSection x)
        ≤ diagonalGridGrowthFactor (E := E) 0 * (c0 0 *
            riemannianFiberNormSq (I := I) (M := M) g₀ (s + 2) (s + 2) x (W.toSection x)) := h
      _ = c0 0 * riemannianFiberNormSq (I := I) (M := M) g₀ (s + 2) (s + 2) x
            (W.toSection x) := by rw [happ, one_mul]
      _ ≤ c0 0 * (fr ^ (s + 1) * Λsf) := mul_le_mul_of_nonneg_left h3 (hc0_nn 0)
  · intro i hi
    refine Finset.sum_le_sum fun q hq => ?_
    have hq_le : q ≤ i := by have := Finset.mem_range.mp hq; omega
    have hint : MeasureTheory.Integrable
        (fun x => diagonalGridGrowthFactor (E := E) q * (c0 0 *
          ∑ l ∈ Finset.range (q + 1),
            riemannianFiberNormSq (I := I) (M := M) g₀ (s + 2) ((s + 2) + l) x
              ((iteratedCovGrad (I := I) g₀ (s + 2) (s + 2) l W).toSection x)))
        (riemannianVolumeMeasure (I := I) (M := M) g₀) := by
      refine MeasureTheory.Integrable.const_mul ?_ _
      refine MeasureTheory.Integrable.const_mul ?_ _
      exact MeasureTheory.integrable_finsetSum (Finset.range (q + 1)) fun l _ =>
        integrable_riemannianFiberNormSq_toSection (I := I) (M := M) g₀ (s + 2) ((s + 2) + l)
          (iteratedCovGrad (I := I) g₀ (s + 2) (s + 2) l W)
    have hkey := normSq_le_integral_of_pointwise_fiberNormSq_le_rs (I := I) (M := M) g₀
      (s + 2) (s + q)
      (iteratedCovGrad (I := I) g₀ (s + 2) s q (pureTrace g₀ g₁ s))
      (fun x => diagonalGridGrowthFactor (E := E) q * (c0 0 *
        ∑ l ∈ Finset.range (q + 1),
          riemannianFiberNormSq (I := I) (M := M) g₀ (s + 2) ((s + 2) + l) x
            ((iteratedCovGrad (I := I) g₀ (s + 2) (s + 2) l W).toSection x)))
      hint (fun x => hpt q x)
    refine le_trans hkey ?_
    rw [MeasureTheory.integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (diagonalGridGrowthFactor_nonneg (E := E) q)
    rw [MeasureTheory.integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (hc0_nn 0)
    rw [MeasureTheory.integral_finsetSum (Finset.range (q + 1)) (fun l _ =>
      integrable_riemannianFiberNormSq_toSection (I := I) (M := M) g₀ (s + 2) ((s + 2) + l)
        (iteratedCovGrad (I := I) g₀ (s + 2) (s + 2) l W))]
    have hterm : ∀ l ∈ Finset.range (q + 1),
        (∫ x, riemannianFiberNormSq (I := I) (M := M) g₀ (s + 2) ((s + 2) + l) x
          ((iteratedCovGrad (I := I) g₀ (s + 2) (s + 2) l W).toSection x)
          ∂(riemannianVolumeMeasure (I := I) (M := M) g₀)) ≤ fr ^ (s + 1) * Fsf i := by
      intro l hl
      have hleq : (∫ x, riemannianFiberNormSq (I := I) (M := M) g₀ (s + 2) ((s + 2) + l) x
          ((iteratedCovGrad (I := I) g₀ (s + 2) (s + 2) l W).toSection x)
          ∂(riemannianVolumeMeasure (I := I) (M := M) g₀)) =
          ‖iteratedCovGrad (I := I) g₀ (s + 2) (s + 2) l W‖ ^ 2 :=
        (_root_.DifferentialGeometry.Analysis.Sobolev.lieFirstOrder_normSq_eq_integral (I := I) (M := M) g₀ (s + 2) ((s + 2) + l)
          (iteratedCovGrad (I := I) g₀ (s + 2) (s + 2) l W)).symm
      rw [hleq]
      exact hWsum i hi l (le_trans (by have := Finset.mem_range.mp hl; omega) hq_le)
    calc (∑ l ∈ Finset.range (q + 1),
          ∫ x, riemannianFiberNormSq (I := I) (M := M) g₀ (s + 2) ((s + 2) + l) x
            ((iteratedCovGrad (I := I) g₀ (s + 2) (s + 2) l W).toSection x)
            ∂(riemannianVolumeMeasure (I := I) (M := M) g₀))
        ≤ ∑ l ∈ Finset.range (q + 1), fr ^ (s + 1) * Fsf i := Finset.sum_le_sum hterm
      _ = ((q : ℝ) + 1) * (fr ^ (s + 1) * Fsf i) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          push_cast
          ring

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
lemma lieCorrectionZero_traceStep_fiber (g₀ g₁ : SmoothRiemannianMetric I M) (p : ℕ)
    (σ : Equiv.Perm (Fin (p + 2))) (x : M) :
    (show Tensor0SSpace (p + 2) I x →L[ℝ] Tensor0SSpace p I x from
      (reindexCoefficientInputSlots (I := I) (M := M) g₀ (p + 2) p
        (pureTrace g₀ g₁ p) σ).toSection x) =
    lieCorrectionZeroTraceStep (I := I) g₁ p σ x := by
  apply ContinuousLinearMap.ext
  intro D
  rw [show ((show Tensor0SSpace (p + 2) I x →L[ℝ] Tensor0SSpace p I x from
      (reindexCoefficientInputSlots (I := I) (M := M) g₀ (p + 2) p
        (pureTrace g₀ g₁ p) σ).toSection x) D) =
      reindexCoefficientInputSlotsFiber (I := I) (p + 2) p σ x
        (show Tensor0SSpace (p + 2) I x →L[ℝ] Tensor0SSpace p I x from
          (pureTrace g₀ g₁ p).toSection x) D from rfl]
  rw [reindexCoefficientInputSlotsFiber_apply (I := I) (p + 2) p σ x _ D]
  rw [show ((show Tensor0SSpace (p + 2) I x →L[ℝ] Tensor0SSpace p I x from
      (pureTrace g₀ g₁ p).toSection x)
      (Tensor0SSpace.ofModel (ContinuousMultilinearMap.domDomCongr σ
        (Tensor0SSpace.toModel D)))) =
      cometricDoubleTraceFib (I := I) g₁ p x
        (Tensor0SSpace.ofModel (ContinuousMultilinearMap.domDomCongr σ
          (Tensor0SSpace.toModel D))) from rfl]
  rw [lieCorrectionZeroTraceStep, ContinuousLinearMap.comp_apply]
  congr 1

def lieCorrectionZeroIVPerm : Equiv.Perm (Fin 3) := Equiv.swap (1 : Fin 3) 2

noncomputable def lieCorrectionZeroVFlat (g₀ g₁ gB : SmoothRiemannianMetric I M) :
    SmoothCcTensor g₀ 0 1 :=
  ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 1 (pureTrace g₀ g₁ 1)
    (metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g₀ g₁ gB)

omit [SigmaCompactSpace M] in
omit [I.Boundaryless] in
lemma lieCorrectionZero_vflat_value (g₀ g₁ gB : SmoothRiemannianMetric I M) (x : M)
    (u : E) :
    Tensor0SSpace.toModel
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 1 I x from
          (lieCorrectionZeroVFlat (I := I) (M := M) g₀ g₁ gB).toSection x)
          (unitTensor (I := I) (M := M) x)) (fun _ : Fin 1 => u) =
      g₁.inner x
        ((PDE.DeTurck.deTurckVF (I := I) g₁ gB : Π b : M, TangentSpace I b) x)
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm u) := by
  have hfib : ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 1 I x from
      (lieCorrectionZeroVFlat (I := I) (M := M) g₀ g₁ gB).toSection x)
      (unitTensor (I := I) (M := M) x)) =
      cometricDoubleTraceFib (I := I) g₁ 1 x
        (metricConnectionDifferenceLoweredFib (I := I) g₁ g₁ gB x) := by
    rw [show (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 1 I x from
        (lieCorrectionZeroVFlat (I := I) (M := M) g₀ g₁ gB).toSection x) =
        (show Tensor0SSpace 3 I x →L[ℝ] Tensor0SSpace 1 I x from
          (pureTrace g₀ g₁ 1).toSection x).comp
          (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 3 I x from
            (metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g₀ g₁ gB).toSection x) from rfl]
    rw [ContinuousLinearMap.comp_apply]
    rw [metricConnectionDifferenceLoweredCoefficient_fiber (I := I) (M := M) g₀ g₁ gB x]
    rfl
  rw [hfib]
  rw [cometricDoubleTraceFib_toModel (I := I) g₁ 1 x]
  rw [modelDoubleTrace_apply (E := E) 1 (cometricLmodel (I := I) g₁ x)]
  rw [cometric_dualTrace_eq_orthoFrame_diag (I := I) g₁ x
    (mem_smoothOrthoFrameNeighborhood_self (I := I) (M := M) x)
    (Tensor0SSpace.toModel (metricConnectionDifferenceLoweredFib (I := I) g₁ g₁ gB x))
    (fun _ : Fin 1 => u)]
  have hterm : ∀ c : Fin (Module.finrank ℝ E),
      Tensor0SSpace.toModel (metricConnectionDifferenceLoweredFib (I := I) g₁ g₁ gB x)
        (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x
            (smoothOrthoFrame (I := I) g₁ x c x))
          (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x
              (smoothOrthoFrame (I := I) g₁ x c x))
            (fun _ : Fin 1 => u))) =
      g₁.inner x (PDE.DeTurck.connectionDifference (I := I) g₁ gB x
        (smoothOrthoFrame (I := I) g₁ x c x) (smoothOrthoFrame (I := I) g₁ x c x))
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm u) := by
    intro c
    rw [metricConnectionDifferenceLoweredFib_toModel (I := I) g₁ g₁ gB x]
    rfl
  rw [Finset.sum_congr rfl (fun c _ => hterm c)]
  rw [PDE.DeTurck.deTurckVF_eq_orthoFrame_trace (I := I) g₁ gB x]
  rw [map_sum, sum_apply]

omit [SigmaCompactSpace M] in
omit [I.Boundaryless] in
lemma lieCorrectionZero_iV_fiber (g₀ g₁ gB : SmoothRiemannianMetric I M) (x : M)
    (B : Tensor0SSpace 2 I x) :
    (show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 1 I x from
      (ccOperatorFieldComp (I := I) (M := M) g₀ 2 3 1
        (reindexCoefficientInputSlots (I := I) (M := M) g₀ 3 1
          (pureTrace g₀ g₁ 1) lieCorrectionZeroIVPerm)
        (slotExtendIter (I := I) (M := M) g₀ 0 1 2
          (lieCorrectionZeroVFlat (I := I) (M := M) g₀ g₁ gB))).toSection x) B =
    Tensor0SBundle.interiorProduct (𝕜 := ℝ) (I := I) 1 x
      ((PDE.DeTurck.deTurckVF (I := I) g₁ gB : Π b : M, TangentSpace I b) x) B := by
  classical
  set V : TangentSpace I x :=
    (PDE.DeTurck.deTurckVF (I := I) g₁ gB : Π b : M, TangentSpace I b) x with hV
  set Vf : Tensor0SSpace 1 I x :=
    (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 1 I x from
      (lieCorrectionZeroVFlat (I := I) (M := M) g₀ g₁ gB).toSection x)
      (unitTensor (I := I) (M := M) x) with hVf
  have hchain : ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 1 I x from
      (ccOperatorFieldComp (I := I) (M := M) g₀ 2 3 1
        (reindexCoefficientInputSlots (I := I) (M := M) g₀ 3 1
          (pureTrace g₀ g₁ 1) lieCorrectionZeroIVPerm)
        (slotExtendIter (I := I) (M := M) g₀ 0 1 2
          (lieCorrectionZeroVFlat (I := I) (M := M) g₀ g₁ gB))).toSection x) B) =
      lieCorrectionZeroTraceStep (I := I) g₁ 1 lieCorrectionZeroIVPerm x
        (DifferentialGeometry.Tensor0SBundle.Tensor0SSpace.rightProductContinuousLinearMap (I := I) (p := 2) (q := 1) x Vf B) := by
    rw [show ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 1 I x from
        (ccOperatorFieldComp (I := I) (M := M) g₀ 2 3 1
          (reindexCoefficientInputSlots (I := I) (M := M) g₀ 3 1
            (pureTrace g₀ g₁ 1) lieCorrectionZeroIVPerm)
          (slotExtendIter (I := I) (M := M) g₀ 0 1 2
            (lieCorrectionZeroVFlat (I := I) (M := M) g₀ g₁ gB))).toSection x) B) =
        (show Tensor0SSpace 3 I x →L[ℝ] Tensor0SSpace 1 I x from
          (reindexCoefficientInputSlots (I := I) (M := M) g₀ 3 1
            (pureTrace g₀ g₁ 1) lieCorrectionZeroIVPerm).toSection x)
          ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 3 I x from
            (slotExtendIter (I := I) (M := M) g₀ 0 1 2
              (lieCorrectionZeroVFlat (I := I) (M := M) g₀ g₁ gB)).toSection x) B) from rfl]
    rw [slotExtendIter_zero_apply g₀ 2 1
      (lieCorrectionZeroVFlat (I := I) (M := M) g₀ g₁ gB) x B]
    rw [← hVf]
    have h := lieCorrectionZero_traceStep_fiber (I := I) (M := M) g₀ g₁ 1 lieCorrectionZeroIVPerm x
    exact congrFun (congrArg DFunLike.coe h)
      (DifferentialGeometry.Tensor0SBundle.Tensor0SSpace.rightProductContinuousLinearMap (I := I) (p := 2) (q := 1) x Vf B)
  rw [hchain]
  apply Tensor0SSpace.toModel_injective
  apply ContinuousMultilinearMap.ext
  intro w
  beta_reduce
  have hLHS : Tensor0SSpace.toModel
      (lieCorrectionZeroTraceStep (I := I) g₁ 1 lieCorrectionZeroIVPerm x
        (DifferentialGeometry.Tensor0SBundle.Tensor0SSpace.rightProductContinuousLinearMap (I := I) (p := 2) (q := 1) x Vf B)) w =
      ∑ c : Fin (Module.finrank ℝ E),
        Tensor0SSpace.toModel B
            ![tangentSpaceModelContinuousLinearEquiv (I := I) x
                (smoothOrthoFrame (I := I) g₁ x c x), w 0] *
          Tensor0SSpace.toModel Vf
            (fun _ : Fin 1 => tangentSpaceModelContinuousLinearEquiv (I := I) x
              (smoothOrthoFrame (I := I) g₁ x c x)) := by
    rw [show lieCorrectionZeroTraceStep (I := I) g₁ 1 lieCorrectionZeroIVPerm x
        (DifferentialGeometry.Tensor0SBundle.Tensor0SSpace.rightProductContinuousLinearMap (I := I) (p := 2) (q := 1) x Vf B) =
        cometricDoubleTraceFib (I := I) g₁ 1 x
          (DifferentialGeometry.Tensor0SBundle.Tensor0SSpace.reindexContinuousLinearMap (I := I) 3 lieCorrectionZeroIVPerm x
            (DifferentialGeometry.Tensor0SBundle.Tensor0SSpace.rightProductContinuousLinearMap (I := I) (p := 2) (q := 1) x Vf B)) from rfl]
    rw [cometricDoubleTraceFib_toModel (I := I) g₁ 1 x]
    rw [modelDoubleTrace_apply (E := E) 1 (cometricLmodel (I := I) g₁ x)]
    rw [cometric_dualTrace_eq_orthoFrame_diag (I := I) g₁ x
      (mem_smoothOrthoFrameNeighborhood_self (I := I) (M := M) x)
      (Tensor0SSpace.toModel
        (DifferentialGeometry.Tensor0SBundle.Tensor0SSpace.reindexContinuousLinearMap (I := I) 3 lieCorrectionZeroIVPerm x
          (DifferentialGeometry.Tensor0SBundle.Tensor0SSpace.rightProductContinuousLinearMap (I := I) (p := 2) (q := 1) x Vf B))) w]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [DifferentialGeometry.Tensor0SBundle.Tensor0SSpace.reindexContinuousLinearMap_apply (I := I) 3 lieCorrectionZeroIVPerm x, Tensor0SSpace.toModel_ofModel]
    rw [ContinuousMultilinearMap.domDomCongr_apply]
    rw [DifferentialGeometry.Tensor0SBundle.Tensor0SSpace.rightProductContinuousLinearMap_apply (I := I) x Vf B, Tensor0SSpace.toModel_ofModel]
    rw [Bundle.continuousMultilinearMap.modelProduct_apply]
    congr 1
    · congr 1
      funext k
      fin_cases k <;> rfl
    · congr 1
      funext k
      fin_cases k ; rfl
  rw [hLHS]
  have hterm : ∀ c : Fin (Module.finrank ℝ E),
      Tensor0SSpace.toModel B
          ![tangentSpaceModelContinuousLinearEquiv (I := I) x
              (smoothOrthoFrame (I := I) g₁ x c x), w 0] *
        Tensor0SSpace.toModel Vf
          (fun _ : Fin 1 => tangentSpaceModelContinuousLinearEquiv (I := I) x
            (smoothOrthoFrame (I := I) g₁ x c x)) =
      (g₁.inner x (smoothOrthoFrame (I := I) g₁ x c x) V) *
        Tensor0SSpace.toModel B
          ![tangentSpaceModelContinuousLinearEquiv (I := I) x
              (smoothOrthoFrame (I := I) g₁ x c x), w 0] := by
    intro c
    rw [hVf, lieCorrectionZero_vflat_value (I := I) (M := M) g₀ g₁ gB x
      (tangentSpaceModelContinuousLinearEquiv (I := I) x
        (smoothOrthoFrame (I := I) g₁ x c x))]
    simp only [ContinuousLinearEquiv.symm_apply_apply]
    rw [← hV]
    rw [g₁.symm x V (smoothOrthoFrame (I := I) g₁ x c x)]
    ring
  rw [Finset.sum_congr rfl (fun c _ => hterm c)]
  have hRHS : Tensor0SSpace.toModel
      (Tensor0SBundle.interiorProduct (𝕜 := ℝ) (I := I) 1 x V B) w =
      Tensor0SSpace.toModel B (Fin.cons (show E from V) (fun k => (show E from w k))) :=
    CurvatureCoefficientDifferenceJetTower.interiorProduct_toModel_eval_pal (I := I) (M := M) 1 x V B w
  rw [hRHS]
  have hrepr := smoothOrthoFrame_sum_inner g₁ x V
  have hexp : Tensor0SSpace.toModel B (Fin.cons (show E from V) (fun k => (show E from w k))) =
      ∑ c : Fin (Module.finrank ℝ E),
        (g₁.inner x (smoothOrthoFrame (I := I) g₁ x c x) V) *
          Tensor0SSpace.toModel B
            (Fin.cons ((smoothOrthoFrame (I := I) g₁ x c x : TangentSpace I x) : E)
              (fun k => (show E from w k))) := by
    have hsum := (Tensor0SSpace.toModel B).map_cons_sum_smul Finset.univ
      (fun c => g₁.inner x (smoothOrthoFrame (I := I) g₁ x c x) V)
      (fun c => ((smoothOrthoFrame (I := I) g₁ x c x : TangentSpace I x) : E))
      (fun k => (show E from w k))
    simp only [smul_eq_mul] at hsum
    rw [← hsum]
    exact congrArg (fun t : TangentSpace I x =>
      Tensor0SSpace.toModel B (Fin.cons (show E from t) (fun k => (show E from w k)))) hrepr
  rw [hexp]
  refine Finset.sum_congr rfl fun c _ => ?_
  congr 1
  congr 1
  funext k
  fin_cases k <;> rfl

noncomputable def lieCorrectionZeroNEndoSec (g₀ g₁ g_bg : SmoothRiemannianMetric I M) :
    ContMDiffSection I (E →L[ℝ] E) ∞
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x) :=
  ⟨fun x : M => lieCorrectionZeroNEndo (I := I) g₀ g₁ g_bg x,
    lieCorrectionZeroNEndo_homSection_contMDiff (I := I) g₀ g₁ g_bg⟩

noncomputable def lieCorrectionZeroIVField (g₀ g₁ gB : SmoothRiemannianMetric I M) :
    SmoothCcTensor g₀ 2 1 :=
  ccOperatorFieldComp (I := I) (M := M) g₀ 2 3 1
    (reindexCoefficientInputSlots (I := I) (M := M) g₀ 3 1
      (pureTrace g₀ g₁ 1) lieCorrectionZeroIVPerm)
    (slotExtendIter (I := I) (M := M) g₀ 0 1 2 (lieCorrectionZeroVFlat (I := I) (M := M) g₀ g₁ gB))

noncomputable def lieCorrectionZeroCdVField (g₀ g₁ gB : SmoothRiemannianMetric I M) :
    SmoothCcTensor g₀ 1 1 :=
  ccOperatorFieldComp (I := I) (M := M) g₀ 1 2 1 (lieCorrectionZeroIVField (I := I) (M := M) g₀ g₁ gB)
    (connectionDifferenceSection (I := I) g₁ g₀)

omit [SigmaCompactSpace M] in
omit [I.Boundaryless] in
lemma lieCorrectionZero_cdV_fiber (g₀ g₁ gB : SmoothRiemannianMetric I M) (x : M)
    (om : Tensor0SSpace 1 I x) :
    (show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 1 I x from
      (lieCorrectionZeroCdVField (I := I) (M := M) g₀ g₁ gB).toSection x) om =
    slotInsertEndomorphism (I := I) (M := M) 1 0 x
      (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x
        ((PDE.DeTurck.deTurckVF (I := I) g₁ gB : Π b : M, TangentSpace I b) x)) om := by
  set V : TangentSpace I x :=
    (PDE.DeTurck.deTurckVF (I := I) g₁ gB : Π b : M, TangentSpace I b) x with hV
  have hstep : ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 1 I x from
      (lieCorrectionZeroCdVField (I := I) (M := M) g₀ g₁ gB).toSection x) om) =
      Tensor0SBundle.interiorProduct (𝕜 := ℝ) (I := I) 1 x V
        (connectionDifferenceFib (I := I) g₁ g₀ x om) := by
    rw [show ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 1 I x from
        (lieCorrectionZeroCdVField (I := I) (M := M) g₀ g₁ gB).toSection x) om) =
        (show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 1 I x from
          (lieCorrectionZeroIVField (I := I) (M := M) g₀ g₁ gB).toSection x)
          ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 2 I x from
            (connectionDifferenceSection (I := I) g₁ g₀).toSection x) om) from rfl]
    rw [show ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 2 I x from
        (connectionDifferenceSection (I := I) g₁ g₀).toSection x) om) =
        (show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 2 I x from
          connectionDifferenceFib (I := I) g₁ g₀ x) om from rfl]
    exact lieCorrectionZero_iV_fiber (I := I) (M := M) g₀ g₁ gB x
      ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 2 I x from
        connectionDifferenceFib (I := I) g₁ g₀ x) om)
  rw [hstep]
  apply Tensor0SSpace.toModel_injective
  apply ContinuousMultilinearMap.ext
  intro w
  beta_reduce
  rw [CurvatureCoefficientDifferenceJetTower.interiorProduct_toModel_eval_pal (I := I) (M := M) 1 x V
    (connectionDifferenceFib (I := I) g₁ g₀ x om) w]
  rw [slotInsertEndomorphism_apply_eval]
  have hLHS : Tensor0SSpace.toModel (connectionDifferenceFib (I := I) g₁ g₀ x om)
      (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x V) w) =
      om (fun _ : Fin 1 => PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x V
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (w 0))) := by
    rw [show Tensor0SSpace.toModel (connectionDifferenceFib (I := I) g₁ g₀ x om)
        (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x V) w) =
        ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 2 I x from
          connectionDifferenceFib (I := I) g₁ g₀ x) om)
          (Fin.cons V
            (fun k => (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (w k))) from rfl]
    rw [connectionDifferenceFib_apply_eval (I := I) g₁ g₀ x om
      (Fin.cons V (fun k => (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (w k)))]
    congr 1
  rw [hLHS]
  rw [_root_.DifferentialGeometry.Analysis.Spectral.CurvatureCoefficientDifferenceJetTower.toModel_om_single_eq_cotangentToDual (I := I) (M := M) x om
    (Function.update w 0
      ((tangentLinearMapToModel
        (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x V)) (w 0)))]
  rw [Function.update_self]
  rw [show (om (fun _ : Fin 1 => PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x V
      ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (w 0))) : ℝ) =
      cotangentToDual (I := I) (x := x) om
        (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x V
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (w 0))) from
    (cotangentToDual_apply (I := I) om _).symm]
  rw [tangentLinearMapToModel_apply, ContinuousLinearEquiv.symm_apply_apply]

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
lemma reindexedPureTrace_fiber_apply (g₀ g₁ : SmoothRiemannianMetric I M) (p : ℕ)
    (σ : Equiv.Perm (Fin (p + 2))) (x : M) (D : Tensor0SSpace (p + 2) I x) :
    (show Tensor0SSpace (p + 2) I x →L[ℝ] Tensor0SSpace p I x from
      (reindexedPureTrace g₀ g₁ p σ).toSection x) D =
    lieCorrectionZeroTraceStep (I := I) g₁ p σ x D := by
  exact congrFun (congrArg DFunLike.coe
    (lieCorrectionZero_traceStep_fiber (I := I) (M := M) g₀ g₁ p σ x)) D

def lieCorrectionZeroSwapOutPerm : Equiv.Perm (Fin 4) :=
  ⟨![0, 1, 3, 2], ![0, 1, 3, 2], by decide, by decide⟩

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
lemma lieCorrectionZero_swapOut_traceStep (g₁ : SmoothRiemannianMetric I M)
    (σ : Equiv.Perm (Fin 4)) (x : M) (Z : Tensor0SSpace 4 I x) :
    DifferentialGeometry.Tensor0SBundle.Tensor0SSpace.reindexContinuousLinearMap (I := I) 2 (Equiv.swap (0 : Fin 2) 1) x
      (lieCorrectionZeroTraceStep (I := I) g₁ 2 σ x Z) =
    lieCorrectionZeroTraceStep (I := I) g₁ 2 (lieCorrectionZeroSwapOutPerm * σ) x Z := by
  apply Tensor0SSpace.toModel_injective
  apply ContinuousMultilinearMap.ext
  intro w
  beta_reduce
  rw [DifferentialGeometry.Tensor0SBundle.Tensor0SSpace.reindexContinuousLinearMap_apply (I := I) 2 (Equiv.swap (0 : Fin 2) 1) x,
    Tensor0SSpace.toModel_ofModel,
    ContinuousMultilinearMap.domDomCongr_apply]
  rw [show lieCorrectionZeroTraceStep (I := I) g₁ 2 σ x Z =
      cometricDoubleTraceFib (I := I) g₁ 2 x
        (DifferentialGeometry.Tensor0SBundle.Tensor0SSpace.reindexContinuousLinearMap (I := I) 4 σ x Z) from rfl]
  rw [show lieCorrectionZeroTraceStep (I := I) g₁ 2 (lieCorrectionZeroSwapOutPerm * σ) x Z =
      cometricDoubleTraceFib (I := I) g₁ 2 x
        (DifferentialGeometry.Tensor0SBundle.Tensor0SSpace.reindexContinuousLinearMap (I := I) 4 (lieCorrectionZeroSwapOutPerm * σ) x Z) from rfl]
  rw [cometricDoubleTraceFib_toModel (I := I) g₁ 2 x, cometricDoubleTraceFib_toModel (I := I) g₁ 2
    x]
  rw [modelDoubleTrace_apply (E := E) 2 (cometricLmodel (I := I) g₁ x),
    modelDoubleTrace_apply (E := E) 2 (cometricLmodel (I := I) g₁ x)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [DifferentialGeometry.Tensor0SBundle.Tensor0SSpace.reindexContinuousLinearMap_apply (I := I) 4 σ x Z, Tensor0SSpace.toModel_ofModel,
    ContinuousMultilinearMap.domDomCongr_apply]
  rw [DifferentialGeometry.Tensor0SBundle.Tensor0SSpace.reindexContinuousLinearMap_apply (I := I) 4 (lieCorrectionZeroSwapOutPerm * σ) x Z, Tensor0SSpace.toModel_ofModel,
    ContinuousMultilinearMap.domDomCongr_apply]
  congr 1
  funext i
  have hpt : ∀ t : Fin 4,
      (Fin.cons (cometricLmodel (I := I) g₁ x
          (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
            ((Module.finBasis ℝ E).cDualBasis k)))
        (Fin.cons ((Module.finBasis ℝ E) k)
          (fun j : Fin 2 => w ((Equiv.swap (0 : Fin 2) 1) j))) : Fin 4 → E) t =
      (Fin.cons (cometricLmodel (I := I) g₁ x
          (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
            ((Module.finBasis ℝ E).cDualBasis k)))
        (Fin.cons ((Module.finBasis ℝ E) k) w) : Fin 4 → E) (lieCorrectionZeroSwapOutPerm t) := by
    intro t
    fin_cases t <;> rfl
  rw [hpt (σ i)]
  rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private lemma lieCorrectionZeroRiemRest_contMDiff (g₀ : SmoothRiemannianMetric I M) :
    ContMDiff I (I.prod 𝓘(ℝ, TensorRSModel 2 4 ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (TensorRSModel 2 4 ℝ E)
        (E := fun z : M => TensorRSSpace 2 4 I z) x
        (TensorRSSpace.ofCLM
          ((lieCorrectionZeroTraceStep (I := I) g₀ 4 lieCorrectionZeroRiemPerm1 x).comp
            (DifferentialGeometry.Tensor0SBundle.Tensor0SSpace.rightProductContinuousLinearMap (I := I) (p := 2) (q := 4) x
              (lieCorrectionZeroRiemLoweredFib (I := I) g₀ x))))) := by
  classical
  apply contMDiff_clm_section_of_pointwise (I := I) (M := M)
    (F₁ := Tensor0SModel 2 ℝ E) (V₁ := fun x : M => Tensor0SSpace 2 I x)
    (F₂ := Tensor0SModel 4 ℝ E) (V₂ := fun x : M => Tensor0SSpace 4 I x)
    (φ := fun x => (lieCorrectionZeroTraceStep (I := I) g₀ 4 lieCorrectionZeroRiemPerm1 x).comp
      (DifferentialGeometry.Tensor0SBundle.Tensor0SSpace.rightProductContinuousLinearMap (I := I) (p := 2) (q := 4) x
        (lieCorrectionZeroRiemLoweredFib (I := I) g₀ x)))
  intro Y
  have hprod := lieCorrectionZero_prod_section_contMDiff (I := I) (p := 2) (q := 4)
    (fun x => Y x) (fun x => lieCorrectionZeroRiemLoweredFib (I := I) g₀ x)
    Y.contMDiff (lieCorrectionZeroRiemLoweredFib_section_contMDiff (I := I) g₀)
  have htr1 := lieCorrectionZeroTraceStep_section_contMDiff (I := I) g₀ 4 lieCorrectionZeroRiemPerm1
    (fun x => DifferentialGeometry.Tensor0SBundle.Tensor0SSpace.rightProductContinuousLinearMap (I := I) x (lieCorrectionZeroRiemLoweredFib (I := I) g₀ x) (Y x))
    hprod
  refine htr1.congr (fun x => ?_)
  rfl

noncomputable def lieCorrectionZeroRiemRestField (g₀ : SmoothRiemannianMetric I M) :
    SmoothCcTensor g₀ 2 4 where
  toSection :=
    { toFun := fun x : M =>
        (show TensorRSSpace 2 4 I x from TensorRSSpace.ofCLM
          ((lieCorrectionZeroTraceStep (I := I) g₀ 4 lieCorrectionZeroRiemPerm1 x).comp
            (DifferentialGeometry.Tensor0SBundle.Tensor0SSpace.rightProductContinuousLinearMap (I := I) (p := 2) (q := 4) x
              (lieCorrectionZeroRiemLoweredFib (I := I) g₀ x))))
      contMDiff_toFun := lieCorrectionZeroRiemRest_contMDiff (I := I) (M := M) g₀ }
  hasCompactSupport := HasCompactSupport.of_compactSpace _

noncomputable def lieCorrectionZeroInsertionField (g₀ g₁ g_bg : SmoothRiemannianMetric I M) :
    SmoothCcTensor g₀ 2 2 :=
  slotInsertEndoCc (I := I) (M := M) g₀ 1 (lieCorrectionZeroNEndoSec (I := I) (M := M) g₀ g₁ g_bg)
    + reindexCoefficientInputSlots (I := I) (M := M) g₀ 2 2
        (rsDomDomCongrSection (I := I) (M := M) g₀ 2 2 (Equiv.swap (0 : Fin 2) 1)
          (slotInsertEndoCc (I := I) (M := M) g₀ 1
            (lieCorrectionZeroNEndoSec (I := I) (M := M) g₀ g₁ g_bg)))
        (Equiv.swap (0 : Fin 2) 1)

noncomputable def lieCorrectionZeroVectorBundleField (g₀ g₁ : SmoothRiemannianMetric I M) :
    SmoothCcTensor g₀ 2 2 :=
  (2 : ℝ) • ccOperatorFieldComp (I := I) (M := M) g₀ 2 4 2
    (reindexedPureTrace g₀ g₁ 2 lieCorrectionZeroVectorBundleTracePermutation)
    (ccOperatorFieldComp (I := I) (M := M) g₀ 2 1 4
      (slotExtendIter (I := I) (M := M) g₀ 0 3 1 (metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g₀ g₁ g₀))
      (lieCorrectionZeroIVField (I := I) (M := M) g₀ g₁ g₀))

noncomputable def lieCorrectionZeroMixedConnectionInnerField (g₀ g₁ : SmoothRiemannianMetric I M) :
    SmoothCcTensor g₀ 2 3 :=
  ccOperatorFieldComp (I := I) (M := M) g₀ 2 5 3
    (reindexedPureTrace g₀ g₁ 3 lieCorrectionZeroMixedConnectionPermutationCycleZeroOneFour)
    (slotExtendIter (I := I) (M := M) g₀ 0 3 2
      (metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g₀ g₁ g₀))

noncomputable def lieCorrectionZeroMixedConnectionLiftedField (g₀ g₁ g_bg : SmoothRiemannianMetric I M) :
    SmoothCcTensor g₀ 2 6 :=
  ccOperatorFieldComp (I := I) (M := M) g₀ 2 3 6
    (slotExtendIter (I := I) (M := M) g₀ 0 3 3
      (metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g₀ g₁ g_bg))
    (lieCorrectionZeroMixedConnectionInnerField (I := I) (M := M) g₀ g₁)

noncomputable def lieCorrectionZeroMixedConnectionOuterField (g₀ g₁ g_bg : SmoothRiemannianMetric I M) :
    SmoothCcTensor g₀ 2 4 :=
  ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 4
    (reindexedPureTrace g₀ g₁ 4 lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoThreeOne)
    (lieCorrectionZeroMixedConnectionLiftedField (I := I) (M := M) g₀ g₁ g_bg)

noncomputable def lieCorrectionZeroMixedConnectionHalfField (g₀ g₁ g_bg : SmoothRiemannianMetric I M)
    (σlast : Equiv.Perm (Fin 4)) : SmoothCcTensor g₀ 2 2 :=
  ccOperatorFieldComp (I := I) (M := M) g₀ 2 4 2
    (reindexedPureTrace g₀ g₁ 2 σlast)
    (lieCorrectionZeroMixedConnectionOuterField (I := I) (M := M) g₀ g₁ g_bg)

noncomputable def lieCorrectionZeroMixedConnectionField (g₀ g₁ g_bg : SmoothRiemannianMetric I M) :
    SmoothCcTensor g₀ 2 2 :=
  (2 : ℝ) • (lieCorrectionZeroMixedConnectionHalfField (I := I) (M := M) g₀ g₁ g_bg lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne
    + lieCorrectionZeroMixedConnectionHalfField (I := I) (M := M) g₀ g₁ g_bg (lieCorrectionZeroSwapOutPerm * lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne))

noncomputable def lieCorrectionZeroRiemannField (g₀ g₁ : SmoothRiemannianMetric I M) :
    SmoothCcTensor g₀ 2 2 :=
  (-1 : ℝ) • ccOperatorFieldComp (I := I) (M := M) g₀ 2 4 2
    (reindexedPureTrace g₀ g₁ 2 lieCorrectionZeroRiemPerm2) (lieCorrectionZeroRiemRestField (I := I) (M := M) g₀)

omit [SigmaCompactSpace M] in
omit [I.Boundaryless] in
lemma lieCorrectionZero_vb_fiber (g₀ g₁ : SmoothRiemannianMetric I M) (x : M)
    (D : Tensor0SSpace 2 I x) :
    (show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from
      (lieCorrectionZeroVectorBundleField (I := I) (M := M) g₀ g₁).toSection x) D =
    lieCorrectionZeroVBFib (I := I) g₀ g₁ x D := by
  have h1 : ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from
      (lieCorrectionZeroVectorBundleField (I := I) (M := M) g₀ g₁).toSection x) D) =
      (2 : ℝ) • ((show Tensor0SSpace 4 I x →L[ℝ] Tensor0SSpace 2 I x from
        (reindexedPureTrace g₀ g₁ 2 lieCorrectionZeroVectorBundleTracePermutation).toSection x)
        ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 4 I x from
          (slotExtendIter (I := I) (M := M) g₀ 0 3 1
            (metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g₀ g₁ g₀)).toSection x)
          ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 1 I x from
            (lieCorrectionZeroIVField (I := I) (M := M) g₀ g₁ g₀).toSection x) D))) := rfl
  rw [h1]
  rw [show ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 1 I x from
      (lieCorrectionZeroIVField (I := I) (M := M) g₀ g₁ g₀).toSection x) D) =
      Tensor0SBundle.interiorProduct (𝕜 := ℝ) (I := I) 1 x
        ((PDE.DeTurck.deTurckVF (I := I) g₁ g₀ : Π b : M, TangentSpace I b) x) D from
    lieCorrectionZero_iV_fiber (I := I) (M := M) g₀ g₁ g₀ x D]
  rw [slotExtendIter_zero_apply g₀ 1 3
    (metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g₀ g₁ g₀) x _, cast_eq]
  rw [metricConnectionDifferenceLoweredCoefficient_fiber (I := I) (M := M) g₀ g₁ g₀ x]
  have h2 := lieCorrectionZero_traceStep_fiber (I := I) (M := M) g₀ g₁ 2 lieCorrectionZeroVectorBundleTracePermutation x
  rw [show ((show Tensor0SSpace 4 I x →L[ℝ] Tensor0SSpace 2 I x from
      (reindexedPureTrace g₀ g₁ 2 lieCorrectionZeroVectorBundleTracePermutation).toSection x)
      (DifferentialGeometry.Tensor0SBundle.Tensor0SSpace.rightProductContinuousLinearMap (I := I) x (metricConnectionDifferenceLoweredFib (I := I) g₁ g₁ g₀ x)
        (Tensor0SBundle.interiorProduct (𝕜 := ℝ) (I := I) 1 x
          ((PDE.DeTurck.deTurckVF (I := I) g₁ g₀ : Π b : M, TangentSpace I b) x) D))) =
      lieCorrectionZeroTraceStep (I := I) g₁ 2 lieCorrectionZeroVectorBundleTracePermutation x
        (DifferentialGeometry.Tensor0SBundle.Tensor0SSpace.rightProductContinuousLinearMap (I := I) x (metricConnectionDifferenceLoweredFib (I := I) g₁ g₁ g₀ x)
          (Tensor0SBundle.interiorProduct (𝕜 := ℝ) (I := I) 1 x
            ((PDE.DeTurck.deTurckVF (I := I) g₁ g₀ : Π b : M, TangentSpace I b) x) D)) from
    congrFun (congrArg DFunLike.coe h2) _]
  rw [show lieCorrectionZeroVBFib (I := I) g₀ g₁ x D =
      (2 : ℝ) • (lieCorrectionZeroTraceStep (I := I) g₁ 2 lieCorrectionZeroVectorBundleTracePermutation x
        ((DifferentialGeometry.Tensor0SBundle.Tensor0SSpace.rightProductContinuousLinearMap (I := I) (p := 1) (q := 3) x
            (metricConnectionDifferenceLoweredFib (I := I) g₁ g₁ g₀ x))
          (Tensor0SBundle.interiorProduct (𝕜 := ℝ) (I := I) 1 x
            ((PDE.DeTurck.deTurckVF (I := I) g₁ g₀ : Π b : M, TangentSpace I b) x) D))) from by
    rw [lieCorrectionZeroVBFib]
    rw [smul_apply]
    rfl]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] in
private lemma lieCorrectionZero_amix_slot_fiber (g₀ g₁ : SmoothRiemannianMetric I M)
    (x : M) (D : Tensor0SSpace 2 I x) :
    (show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 5 I x from
      (slotExtendIter (I := I) (M := M) g₀ 0 3 2
        (metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g₀ g₁ g₀)).toSection x) D =
    (DifferentialGeometry.Tensor0SBundle.Tensor0SSpace.rightProductContinuousLinearMap (I := I) (p := 2) (q := 3) x
      (metricConnectionDifferenceLoweredFib (I := I) g₁ g₁ g₀ x)) D := by
  rw [slotExtendIter_zero_apply g₀ 2 3
    (metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g₀ g₁ g₀) x D, cast_eq]
  rw [metricConnectionDifferenceLoweredCoefficient_fiber (I := I) (M := M) g₀ g₁ g₀ x]

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
lemma lieCorrectionZero_amix_inner_fiber (g₀ g₁ : SmoothRiemannianMetric I M)
    (x : M) (D : Tensor0SSpace 2 I x) :
    (show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 3 I x from
      (lieCorrectionZeroMixedConnectionInnerField (I := I) (M := M) g₀ g₁).toSection x) D =
    lieCorrectionZeroTraceStep (I := I) g₁ 3 lieCorrectionZeroMixedConnectionPermutationCycleZeroOneFour x
      ((DifferentialGeometry.Tensor0SBundle.Tensor0SSpace.rightProductContinuousLinearMap (I := I) (p := 2) (q := 3) x
        (metricConnectionDifferenceLoweredFib (I := I) g₁ g₁ g₀ x)) D) := by
  change (show Tensor0SSpace 5 I x →L[ℝ] Tensor0SSpace 3 I x from
      (reindexedPureTrace g₀ g₁ 3 lieCorrectionZeroMixedConnectionPermutationCycleZeroOneFour).toSection x)
        ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 5 I x from
          (slotExtendIter (I := I) (M := M) g₀ 0 3 2
            (metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g₀ g₁ g₀)).toSection x) D) = _
  rw [lieCorrectionZero_amix_slot_fiber (I := I) (M := M) g₀ g₁ x D]
  exact reindexedPureTrace_fiber_apply g₀ g₁ 3 lieCorrectionZeroMixedConnectionPermutationCycleZeroOneFour x _

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
lemma lieCorrectionZero_amix_middle_fiber (g₀ g₁ g_bg : SmoothRiemannianMetric I M)
    (x : M) (D : Tensor0SSpace 2 I x) :
    (show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 6 I x from
      (lieCorrectionZeroMixedConnectionLiftedField (I := I) (M := M) g₀ g₁ g_bg).toSection x) D =
    (DifferentialGeometry.Tensor0SBundle.Tensor0SSpace.rightProductContinuousLinearMap (I := I) (p := 3) (q := 3) x
      (metricConnectionDifferenceLoweredFib (I := I) g₁ g₁ g_bg x))
      (lieCorrectionZeroTraceStep (I := I) g₁ 3 lieCorrectionZeroMixedConnectionPermutationCycleZeroOneFour x
        ((DifferentialGeometry.Tensor0SBundle.Tensor0SSpace.rightProductContinuousLinearMap (I := I) (p := 2) (q := 3) x
          (metricConnectionDifferenceLoweredFib (I := I) g₁ g₁ g₀ x)) D)) := by
  change (show Tensor0SSpace 3 I x →L[ℝ] Tensor0SSpace 6 I x from
      (slotExtendIter (I := I) (M := M) g₀ 0 3 3
        (metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g₀ g₁ g_bg)).toSection x)
      ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 3 I x from
        (lieCorrectionZeroMixedConnectionInnerField (I := I) (M := M) g₀ g₁).toSection x) D) = _
  rw [lieCorrectionZero_amix_inner_fiber (I := I) (M := M) g₀ g₁ x D]
  rw [slotExtendIter_zero_apply g₀ 3 3
    (metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g₀ g₁ g_bg) x _, cast_eq]
  rw [metricConnectionDifferenceLoweredCoefficient_fiber (I := I) (M := M) g₀ g₁ g_bg x]

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
lemma lieCorrectionZeroMixedConnectionOuterField_toSection (g₀ g₁ g_bg : SmoothRiemannianMetric I M)
    (x : M) :
    (lieCorrectionZeroMixedConnectionOuterField (I := I) (M := M) g₀ g₁ g_bg).toSection x =
      (show Tensor0SSpace 6 I x →L[ℝ] Tensor0SSpace 4 I x from
        (reindexedPureTrace g₀ g₁ 4 lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoThreeOne).toSection x).comp
        (show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 6 I x from
          (lieCorrectionZeroMixedConnectionLiftedField (I := I) (M := M) g₀ g₁ g_bg).toSection x) :=
  operatorFieldComposition_toSection (I := I) (M := M) g₀ 2 6 4
    (reindexedPureTrace g₀ g₁ 4 lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoThreeOne)
    (lieCorrectionZeroMixedConnectionLiftedField (I := I) (M := M) g₀ g₁ g_bg) x

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
lemma lieCorrectionZero_amix_outer_fiber (g₀ g₁ g_bg : SmoothRiemannianMetric I M)
    (x : M) (D : Tensor0SSpace 2 I x) :
    (show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 4 I x from
      (lieCorrectionZeroMixedConnectionOuterField (I := I) (M := M) g₀ g₁ g_bg).toSection x) D =
    lieCorrectionZeroTraceStep (I := I) g₁ 4 lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoThreeOne x
      ((DifferentialGeometry.Tensor0SBundle.Tensor0SSpace.rightProductContinuousLinearMap (I := I) (p := 3) (q := 3) x
        (metricConnectionDifferenceLoweredFib (I := I) g₁ g₁ g_bg x))
        (lieCorrectionZeroTraceStep (I := I) g₁ 3 lieCorrectionZeroMixedConnectionPermutationCycleZeroOneFour x
          ((DifferentialGeometry.Tensor0SBundle.Tensor0SSpace.rightProductContinuousLinearMap (I := I) (p := 2) (q := 3) x
            (metricConnectionDifferenceLoweredFib (I := I) g₁ g₁ g₀ x)) D))) := by
  rw [lieCorrectionZeroMixedConnectionOuterField_toSection (I := I) (M := M) g₀ g₁ g_bg x,
    ContinuousLinearMap.comp_apply]
  rw [lieCorrectionZero_amix_middle_fiber (I := I) (M := M) g₀ g₁ g_bg x D]
  exact reindexedPureTrace_fiber_apply g₀ g₁ 4 lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoThreeOne x _

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
lemma lieCorrectionZeroMixedConnectionHalfField_toSection (g₀ g₁ g_bg : SmoothRiemannianMetric I M)
    (σlast : Equiv.Perm (Fin 4)) (x : M) :
    (lieCorrectionZeroMixedConnectionHalfField (I := I) (M := M) g₀ g₁ g_bg σlast).toSection x =
      (show Tensor0SSpace 4 I x →L[ℝ] Tensor0SSpace 2 I x from
        (reindexedPureTrace g₀ g₁ 2 σlast).toSection x).comp
        (show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 4 I x from
          (lieCorrectionZeroMixedConnectionOuterField (I := I) (M := M) g₀ g₁ g_bg).toSection x) :=
  operatorFieldComposition_toSection (I := I) (M := M) g₀ 2 4 2
    (reindexedPureTrace g₀ g₁ 2 σlast)
    (lieCorrectionZeroMixedConnectionOuterField (I := I) (M := M) g₀ g₁ g_bg) x

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
omit [I.Boundaryless] in
lemma lieCorrectionZero_amixhalf_fiber (g₀ g₁ g_bg : SmoothRiemannianMetric I M)
    (σlast : Equiv.Perm (Fin 4)) (x : M) (D : Tensor0SSpace 2 I x) :
    (show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from
      (lieCorrectionZeroMixedConnectionHalfField (I := I) (M := M) g₀ g₁ g_bg σlast).toSection x) D =
    lieCorrectionZeroTraceStep (I := I) g₁ 2 σlast x
      ((lieCorrectionZeroTraceStep (I := I) g₁ 4 lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoThreeOne x)
        ((DifferentialGeometry.Tensor0SBundle.Tensor0SSpace.rightProductContinuousLinearMap (I := I) (p := 3) (q := 3) x
            (metricConnectionDifferenceLoweredFib (I := I) g₁ g₁ g_bg x))
          ((lieCorrectionZeroTraceStep (I := I) g₁ 3 lieCorrectionZeroMixedConnectionPermutationCycleZeroOneFour x)
            ((DifferentialGeometry.Tensor0SBundle.Tensor0SSpace.rightProductContinuousLinearMap (I := I) (p := 2) (q := 3) x
                (metricConnectionDifferenceLoweredFib (I := I) g₁ g₁ g₀ x)) D)))) := by
  rw [lieCorrectionZeroMixedConnectionHalfField_toSection (I := I) (M := M) g₀ g₁ g_bg σlast x,
    ContinuousLinearMap.comp_apply]
  rw [lieCorrectionZero_amix_outer_fiber (I := I) (M := M) g₀ g₁ g_bg x D]
  exact reindexedPureTrace_fiber_apply g₀ g₁ 2 σlast x _

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
omit [I.Boundaryless] in
lemma lieCorrectionZero_amix_fiber (g₀ g₁ g_bg : SmoothRiemannianMetric I M) (x : M)
    (D : Tensor0SSpace 2 I x) :
    (show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from
      (lieCorrectionZeroMixedConnectionField (I := I) (M := M) g₀ g₁ g_bg).toSection x) D =
    lieCorrectionZeroMixedConnectionFib (I := I) g₀ g₁ g_bg x D := by
  have h1 : ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from
      (lieCorrectionZeroMixedConnectionField (I := I) (M := M) g₀ g₁ g_bg).toSection x) D) =
      (2 : ℝ) • (((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from
        (lieCorrectionZeroMixedConnectionHalfField (I := I) (M := M) g₀ g₁ g_bg lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne).toSection x) D) +
        ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from
          (lieCorrectionZeroMixedConnectionHalfField (I := I) (M := M) g₀ g₁ g_bg
            (lieCorrectionZeroSwapOutPerm * lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne)).toSection x) D)) := rfl
  rw [h1]
  rw [lieCorrectionZero_amixhalf_fiber (I := I) (M := M) g₀ g₁ g_bg lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne x D]
  rw [lieCorrectionZero_amixhalf_fiber (I := I) (M := M) g₀ g₁ g_bg (lieCorrectionZeroSwapOutPerm * lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne) x D]
  rw [← lieCorrectionZero_swapOut_traceStep (I := I) (M := M) g₁ lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne x _]
  rw [show lieCorrectionZeroMixedConnectionFib (I := I) g₀ g₁ g_bg x D =
      (2 : ℝ) • (lieCorrectionZeroMixedConnectionHalfFib (I := I) g₀ g₁ g_bg x D +
        (DifferentialGeometry.Tensor0SBundle.Tensor0SSpace.reindexContinuousLinearMap (I := I) 2 (Equiv.swap 0 1) x)
          (lieCorrectionZeroMixedConnectionHalfFib (I := I) g₀ g₁ g_bg x D)) from by
    rw [lieCorrectionZeroMixedConnectionFib]
    rw [smul_apply, add_apply,
      ContinuousLinearMap.comp_apply]]
  apply congrArg (fun Z : Tensor0SSpace 2 I x => (2 : ℝ) • Z)
  apply congrArg₂ (fun A B : Tensor0SSpace 2 I x => A + B)
  · exact (lieCorrectionZeroMixedConnectionHalfFib_apply
      (I := I) g₀ g₁ g_bg x D).symm
  · exact congrArg
      (DifferentialGeometry.Tensor0SBundle.Tensor0SSpace.reindexContinuousLinearMap (I := I) 2 (Equiv.swap 0 1) x)
      (lieCorrectionZeroMixedConnectionHalfFib_apply
        (I := I) g₀ g₁ g_bg x D).symm

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
lemma lieCorrectionZero_riem_fiber (g₀ g₁ : SmoothRiemannianMetric I M) (x : M)
    (D : Tensor0SSpace 2 I x) :
    (show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from
      (lieCorrectionZeroRiemannField (I := I) (M := M) g₀ g₁).toSection x) D =
    lieCorrectionZeroRiemFib (I := I) g₀ g₁ x D := by
  have h1 : ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from
      (lieCorrectionZeroRiemannField (I := I) (M := M) g₀ g₁).toSection x) D) =
      (-1 : ℝ) • ((show Tensor0SSpace 4 I x →L[ℝ] Tensor0SSpace 2 I x from
        (reindexedPureTrace g₀ g₁ 2 lieCorrectionZeroRiemPerm2).toSection x)
        ((lieCorrectionZeroTraceStep (I := I) g₀ 4 lieCorrectionZeroRiemPerm1 x)
          ((DifferentialGeometry.Tensor0SBundle.Tensor0SSpace.rightProductContinuousLinearMap (I := I) (p := 2) (q := 4) x
              (lieCorrectionZeroRiemLoweredFib (I := I) g₀ x)) D))) := rfl
  rw [h1]
  rw [show ((show Tensor0SSpace 4 I x →L[ℝ] Tensor0SSpace 2 I x from
      (reindexedPureTrace g₀ g₁ 2 lieCorrectionZeroRiemPerm2).toSection x)
      ((lieCorrectionZeroTraceStep (I := I) g₀ 4 lieCorrectionZeroRiemPerm1 x)
        ((DifferentialGeometry.Tensor0SBundle.Tensor0SSpace.rightProductContinuousLinearMap (I := I) (p := 2) (q := 4) x
            (lieCorrectionZeroRiemLoweredFib (I := I) g₀ x)) D))) =
      lieCorrectionZeroTraceStep (I := I) g₁ 2 lieCorrectionZeroRiemPerm2 x
        ((lieCorrectionZeroTraceStep (I := I) g₀ 4 lieCorrectionZeroRiemPerm1 x)
          ((DifferentialGeometry.Tensor0SBundle.Tensor0SSpace.rightProductContinuousLinearMap (I := I) (p := 2) (q := 4) x
              (lieCorrectionZeroRiemLoweredFib (I := I) g₀ x)) D)) from
    congrFun (congrArg DFunLike.coe
      (lieCorrectionZero_traceStep_fiber (I := I) (M := M) g₀ g₁ 2 lieCorrectionZeroRiemPerm2 x)) _]
  rw [show lieCorrectionZeroRiemFib (I := I) g₀ g₁ x D =
      (-1 : ℝ) • (lieCorrectionZeroTraceStep (I := I) g₁ 2 lieCorrectionZeroRiemPerm2 x
        ((lieCorrectionZeroTraceStep (I := I) g₀ 4 lieCorrectionZeroRiemPerm1 x)
          ((DifferentialGeometry.Tensor0SBundle.Tensor0SSpace.rightProductContinuousLinearMap (I := I) (p := 2) (q := 4) x
              (lieCorrectionZeroRiemLoweredFib (I := I) g₀ x)) D))) from by
    rw [lieCorrectionZeroRiemFib]
    rw [smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply]]

omit [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
lemma lieCorrectionZero_insert_fiber (g₀ g₁ g_bg : SmoothRiemannianMetric I M) (x : M)
    (D : Tensor0SSpace 2 I x) (m : Fin 2 → E) :
    Tensor0SSpace.toModel
        ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from
          (lieCorrectionZeroInsertionField (I := I) (M := M) g₀ g₁ g_bg).toSection x) D) m =
    Tensor0SSpace.toModel (lieCorrectionZeroInsertionFib (I := I) g₀ g₁ g_bg x D) m := by
  have hsplit : ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from
      (lieCorrectionZeroInsertionField (I := I) (M := M) g₀ g₁ g_bg).toSection x) D) =
      ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from
        (slotInsertEndoCc (I := I) (M := M) g₀ 1
          (lieCorrectionZeroNEndoSec (I := I) (M := M) g₀ g₁ g_bg)).toSection x) D) +
      ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from
        (reindexCoefficientInputSlots (I := I) (M := M) g₀ 2 2
          (rsDomDomCongrSection (I := I) (M := M) g₀ 2 2 (Equiv.swap (0 : Fin 2) 1)
            (slotInsertEndoCc (I := I) (M := M) g₀ 1
              (lieCorrectionZeroNEndoSec (I := I) (M := M) g₀ g₁ g_bg)))
          (Equiv.swap (0 : Fin 2) 1)).toSection x) D) := rfl
  rw [hsplit, Tensor0SSpace.toModel_add, add_apply]
  rw [lieCorrectionZeroInsertionFib_toModel (I := I) g₀ g₁ g_bg x D m]
  have hterm1 : Tensor0SSpace.toModel
      ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from
        (slotInsertEndoCc (I := I) (M := M) g₀ 1
          (lieCorrectionZeroNEndoSec (I := I) (M := M) g₀ g₁ g_bg)).toSection x) D) m =
      Tensor0SSpace.toModel D
        (Function.update m 0
          ((tangentLinearMapToModel (lieCorrectionZeroNEndo (I := I) g₀ g₁ g_bg x))
            (m 0))) := by
    rw [show ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from
        (slotInsertEndoCc (I := I) (M := M) g₀ 1
          (lieCorrectionZeroNEndoSec (I := I) (M := M) g₀ g₁ g_bg)).toSection x) D) =
        slotInsertEndomorphism (I := I) (M := M) 2 0 x
          (lieCorrectionZeroNEndo (I := I) g₀ g₁ g_bg x) D from rfl]
    rw [slotInsertEndomorphism_apply_eval]
  have hterm2 : Tensor0SSpace.toModel
      ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from
        (reindexCoefficientInputSlots (I := I) (M := M) g₀ 2 2
          (rsDomDomCongrSection (I := I) (M := M) g₀ 2 2 (Equiv.swap (0 : Fin 2) 1)
            (slotInsertEndoCc (I := I) (M := M) g₀ 1
              (lieCorrectionZeroNEndoSec (I := I) (M := M) g₀ g₁ g_bg)))
          (Equiv.swap (0 : Fin 2) 1)).toSection x) D) m =
      Tensor0SSpace.toModel D
        (Function.update m 1
          ((tangentLinearMapToModel (lieCorrectionZeroNEndo (I := I) g₀ g₁ g_bg x))
            (m 1))) := by
    rw [show ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from
        (reindexCoefficientInputSlots (I := I) (M := M) g₀ 2 2
          (rsDomDomCongrSection (I := I) (M := M) g₀ 2 2 (Equiv.swap (0 : Fin 2) 1)
            (slotInsertEndoCc (I := I) (M := M) g₀ 1
              (lieCorrectionZeroNEndoSec (I := I) (M := M) g₀ g₁ g_bg)))
          (Equiv.swap (0 : Fin 2) 1)).toSection x) D) =
        reindexCoefficientInputSlotsFiber (I := I) 2 2 (Equiv.swap (0 : Fin 2) 1) x
          (show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from
            (rsDomDomCongrSection (I := I) (M := M) g₀ 2 2 (Equiv.swap (0 : Fin 2) 1)
              (slotInsertEndoCc (I := I) (M := M) g₀ 1
                (lieCorrectionZeroNEndoSec (I := I) (M := M) g₀ g₁ g_bg))).toSection x) D from rfl]
    rw [reindexCoefficientInputSlotsFiber_apply (I := I) 2 2 (Equiv.swap (0 : Fin 2) 1) x _ D]
    rw [show ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from
        (rsDomDomCongrSection (I := I) (M := M) g₀ 2 2 (Equiv.swap (0 : Fin 2) 1)
          (slotInsertEndoCc (I := I) (M := M) g₀ 1
            (lieCorrectionZeroNEndoSec (I := I) (M := M) g₀ g₁ g_bg))).toSection x)
        (Tensor0SSpace.ofModel
          (ContinuousMultilinearMap.domDomCongr (Equiv.swap (0 : Fin 2) 1)
            (Tensor0SSpace.toModel D)))) =
        tensorRSDomDomCongr (I := I) (M := M) (Equiv.swap (0 : Fin 2) 1)
          ((slotInsertEndoCc (I := I) (M := M) g₀ 1
            (lieCorrectionZeroNEndoSec (I := I) (M := M) g₀ g₁ g_bg)).toSection x)
          (Tensor0SSpace.ofModel
            (ContinuousMultilinearMap.domDomCongr (Equiv.swap (0 : Fin 2) 1)
              (Tensor0SSpace.toModel D))) from rfl]
    rw [toModel_rsDomDomCongr_apply (I := I) (M := M) (Equiv.swap (0 : Fin 2) 1)
      ((slotInsertEndoCc (I := I) (M := M) g₀ 1
        (lieCorrectionZeroNEndoSec (I := I) (M := M) g₀ g₁ g_bg)).toSection x)
      (Tensor0SSpace.ofModel
        (ContinuousMultilinearMap.domDomCongr (Equiv.swap (0 : Fin 2) 1)
          (Tensor0SSpace.toModel D)))]
    rw [ContinuousMultilinearMap.domDomCongr_apply]
    rw [show ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from
        (slotInsertEndoCc (I := I) (M := M) g₀ 1
          (lieCorrectionZeroNEndoSec (I := I) (M := M) g₀ g₁ g_bg)).toSection x)
        (Tensor0SSpace.ofModel
          (ContinuousMultilinearMap.domDomCongr (Equiv.swap (0 : Fin 2) 1)
            (Tensor0SSpace.toModel D)))) =
        slotInsertEndomorphism (I := I) (M := M) 2 0 x
          (lieCorrectionZeroNEndo (I := I) g₀ g₁ g_bg x)
          (Tensor0SSpace.ofModel
            (ContinuousMultilinearMap.domDomCongr (Equiv.swap (0 : Fin 2) 1)
              (Tensor0SSpace.toModel D))) from rfl]
    rw [slotInsertEndomorphism_apply_eval (I := I) (M := M) 2 0 x
      (lieCorrectionZeroNEndo (I := I) g₀ g₁ g_bg x)
      (Tensor0SSpace.ofModel
        (ContinuousMultilinearMap.domDomCongr (Equiv.swap (0 : Fin 2) 1)
          (Tensor0SSpace.toModel D)))
      (fun i => m ((Equiv.swap (0 : Fin 2) 1) i))]
    rw [Tensor0SSpace.toModel_ofModel, ContinuousMultilinearMap.domDomCongr_apply]
    have harg : (fun k => Function.update (fun i => m ((Equiv.swap (0 : Fin 2) 1) i)) 0
          ((tangentLinearMapToModel (lieCorrectionZeroNEndo (I := I) g₀ g₁ g_bg x))
            ((fun i => m ((Equiv.swap (0 : Fin 2) 1) i)) 0))
          ((Equiv.swap (0 : Fin 2) 1) k))
        = Function.update m 1
          ((tangentLinearMapToModel (lieCorrectionZeroNEndo (I := I) g₀ g₁ g_bg x))
            (m 1)) := by
      funext k
      have hswap0 : (Equiv.swap (0 : Fin 2) 1) 0 = 1 := Equiv.swap_apply_left 0 1
      have hswap1 : (Equiv.swap (0 : Fin 2) 1) 1 = 0 := Equiv.swap_apply_right 0 1
      simp only [Function.update_apply]
      rw [hswap0, Equiv.swap_apply_self]
      have hcond : ((Equiv.swap (0 : Fin 2) 1) k = 0) = (k = 1) := by
        apply propext
        constructor
        · intro h
          have h2 := congrArg (Equiv.swap (0 : Fin 2) 1) h
          rwa [Equiv.swap_apply_self, hswap0] at h2
        · intro h
          rw [h, hswap1]
      simp only [hcond]
    rw [harg]
  rw [hterm1, hterm2]

omit [SigmaCompactSpace M] in
omit [I.Boundaryless] in
theorem lieCorrectionZero_total_decomp (g₀ g₁ g_bg : SmoothRiemannianMetric I M) :
    lieCorrectionZeroField (I := I) (M := M) g₀ g₁ g_bg =
      lieCorrectionZeroInsertionField (I := I) (M := M) g₀ g₁ g_bg + lieCorrectionZeroVectorBundleField (I := I) (M := M) g₀ g₁
        + lieCorrectionZeroMixedConnectionField (I := I) (M := M) g₀ g₁ g_bg + lieCorrectionZeroRiemannField (I := I) (M := M) g₀ g₁ := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  apply ContinuousLinearMap.ext
  intro D
  apply Tensor0SSpace.toModel_injective
  apply ContinuousMultilinearMap.ext
  intro m
  beta_reduce
  have hRHS : ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from
      ((lieCorrectionZeroInsertionField (I := I) (M := M) g₀ g₁ g_bg + lieCorrectionZeroVectorBundleField (I := I) (M := M) g₀ g₁
        + lieCorrectionZeroMixedConnectionField (I := I) (M := M) g₀ g₁ g_bg
        + lieCorrectionZeroRiemannField (I := I) (M := M) g₀ g₁).toSection x)) D) =
      ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from
        (lieCorrectionZeroInsertionField (I := I) (M := M) g₀ g₁ g_bg).toSection x) D) +
      ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from
        (lieCorrectionZeroVectorBundleField (I := I) (M := M) g₀ g₁).toSection x) D) +
      ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from
        (lieCorrectionZeroMixedConnectionField (I := I) (M := M) g₀ g₁ g_bg).toSection x) D) +
      ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from
        (lieCorrectionZeroRiemannField (I := I) (M := M) g₀ g₁).toSection x) D) := rfl
  have hLHS : ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from
      (lieCorrectionZeroField (I := I) (M := M) g₀ g₁ g_bg).toSection x) D) =
      lieCorrectionZeroInsertionFib (I := I) g₀ g₁ g_bg x D + lieCorrectionZeroVBFib (I := I) g₀ g₁ x D
        + lieCorrectionZeroMixedConnectionFib (I := I) g₀ g₁ g_bg x D + lieCorrectionZeroRiemFib (I := I) g₀ g₁ x D := by
    rw [show ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from
        (lieCorrectionZeroField (I := I) (M := M) g₀ g₁ g_bg).toSection x) D) =
        lieCorrectionZeroTotalFib (I := I) g₀ g₁ g_bg x D from rfl]
    rw [lieCorrectionZeroTotalFib]
    rw [add_apply, add_apply,
      add_apply]
  rw [hRHS, hLHS]
  rw [Tensor0SSpace.toModel_add, Tensor0SSpace.toModel_add, Tensor0SSpace.toModel_add,
    Tensor0SSpace.toModel_add, Tensor0SSpace.toModel_add, Tensor0SSpace.toModel_add,
    add_apply, add_apply, add_apply, add_apply, add_apply, add_apply]
  rw [lieCorrectionZero_insert_fiber (I := I) (M := M) g₀ g₁ g_bg x D m]
  rw [lieCorrectionZero_vb_fiber (I := I) (M := M) g₀ g₁ x D]
  rw [lieCorrectionZero_amix_fiber (I := I) (M := M) g₀ g₁ g_bg x D]
  rw [lieCorrectionZero_riem_fiber (I := I) (M := M) g₀ g₁ x D]

omit [CompactSpace M] [SigmaCompactSpace M] in
omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma lieCorrectionZero_iteratedCovGrad_sub (g : SmoothRiemannianMetric I M) (r s q : ℕ)
    (A B : SmoothCcTensor g r s) :
    iteratedCovGrad (I := I) g r s q (A - B) =
      iteratedCovGrad (I := I) g r s q A - iteratedCovGrad (I := I) g r s q B := by
  rw [sub_eq_add_neg, iteratedCovGrad_add, iteratedCovGrad_neg, sub_eq_add_neg]

omit [CompactSpace M] in
omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
lemma lieCorrectionZero_normSq_iteratedCovGrad_sub_le (g : SmoothRiemannianMetric I M) (r s q : ℕ)
    (A B : SmoothCcTensor g r s) :
    ‖iteratedCovGrad (I := I) g r s q (A - B)‖ ^ 2 ≤
      2 * ‖iteratedCovGrad (I := I) g r s q A‖ ^ 2 +
        2 * ‖iteratedCovGrad (I := I) g r s q B‖ ^ 2 := by
  have h := lieFirstOrder_normSq_iteratedCovGrad_add_le (I := I) (M := M) g r s q A (-B)
  rw [show A + -B = A - B from (sub_eq_add_neg A B).symm] at h
  rw [iteratedCovGrad_neg, norm_neg] at h
  exact h

omit [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M]
    [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
lemma lieCorrectionZero_riemannianFiberNormSq_toSection_sub_le (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (A B : SmoothCcTensor g r s) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g r s x ((A - B).toSection x) ≤
      2 * riemannianFiberNormSq (I := I) (M := M) g r s x (A.toSection x) +
        2 * riemannianFiberNormSq (I := I) (M := M) g r s x (B.toSection x) := by
  rw [show (A - B).toSection x = A.toSection x + (-(B.toSection x)) from by
    rw [SmoothCcTensor.toSection_sub]; rfl]
  refine le_trans (riemannianFiberNormSq_add_le (I := I) (M := M) g r s x _ _) ?_
  rw [DifferentialGeometry.TensorMetric.riemannianFiberNormSq_neg (I := I) (M := M) g r s x (B.toSection x)]

omit [SigmaCompactSpace M] in
omit [I.Boundaryless] in
lemma lieCorrectionZero_NEndoIns_decomp (g₀ g₁ g_bg : SmoothRiemannianMetric I M) :
    slotInsertEndoCc (I := I) (M := M) g₀ 0 (lieCorrectionZeroNEndoSec (I := I) (M := M) g₀ g₁ g_bg) =
      lieCorrectionZeroCdVField (I := I) (M := M) g₀ g₁ g₀ - lieCorrectionZeroCdVField (I := I) (M := M) g₀ g₁ g_bg
        - DifferentialGeometry.PDE.RicciFlow.deTurckVectorFieldCovariantDerivativeEndomorphismInsert
            (I := I) (M := M) g₀ g₁ g₀ := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  apply ContinuousLinearMap.ext
  intro om
  apply Tensor0SSpace.toModel_injective
  apply ContinuousMultilinearMap.ext
  intro w
  beta_reduce
  have hRHS : ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 1 I x from
      ((lieCorrectionZeroCdVField (I := I) (M := M) g₀ g₁ g₀ - lieCorrectionZeroCdVField (I := I) (M := M) g₀ g₁ g_bg
        - DifferentialGeometry.PDE.RicciFlow.deTurckVectorFieldCovariantDerivativeEndomorphismInsert
            (I := I) (M := M) g₀ g₁ g₀).toSection x)) om) =
      ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 1 I x from
        (lieCorrectionZeroCdVField (I := I) (M := M) g₀ g₁ g₀).toSection x) om) -
      ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 1 I x from
        (lieCorrectionZeroCdVField (I := I) (M := M) g₀ g₁ g_bg).toSection x) om) -
      ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 1 I x from
        (DifferentialGeometry.PDE.RicciFlow.deTurckVectorFieldCovariantDerivativeEndomorphismInsert
          (I := I) (M := M) g₀ g₁ g₀).toSection x) om) := rfl
  rw [hRHS]
  rw [lieCorrectionZero_cdV_fiber (I := I) (M := M) g₀ g₁ g₀ x om,
    lieCorrectionZero_cdV_fiber (I := I) (M := M) g₀ g₁ g_bg x om]
  have hWfib : ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 1 I x from
      (DifferentialGeometry.PDE.RicciFlow.deTurckVectorFieldCovariantDerivativeEndomorphismInsert
        (I := I) (M := M) g₀ g₁ g₀).toSection x) om) =
      slotInsertEndomorphism (I := I) (M := M) 1 0 x (deTurckVectorFieldCovariantDerivativeEndomorphism (I := I) g₁ g₀ x) om := rfl
  rw [hWfib]
  have hLHS : ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 1 I x from
      (slotInsertEndoCc (I := I) (M := M) g₀ 0
        (lieCorrectionZeroNEndoSec (I := I) (M := M) g₀ g₁ g_bg)).toSection x) om) =
      slotInsertEndomorphism (I := I) (M := M) 1 0 x
        (lieCorrectionZeroNEndo (I := I) g₀ g₁ g_bg x) om := rfl
  rw [hLHS]
  rw [Tensor0SSpace.toModel_sub, Tensor0SSpace.toModel_sub,
    sub_apply, sub_apply]
  rw [slotInsertEndomorphism_apply_eval, slotInsertEndomorphism_apply_eval,
    slotInsertEndomorphism_apply_eval, slotInsertEndomorphism_apply_eval]
  rw [_root_.DifferentialGeometry.Analysis.Spectral.CurvatureCoefficientDifferenceJetTower.toModel_om_single_eq_cotangentToDual (I := I) (M := M) x om _,
    _root_.DifferentialGeometry.Analysis.Spectral.CurvatureCoefficientDifferenceJetTower.toModel_om_single_eq_cotangentToDual (I := I) (M := M) x om _,
    _root_.DifferentialGeometry.Analysis.Spectral.CurvatureCoefficientDifferenceJetTower.toModel_om_single_eq_cotangentToDual (I := I) (M := M) x om _,
    _root_.DifferentialGeometry.Analysis.Spectral.CurvatureCoefficientDifferenceJetTower.toModel_om_single_eq_cotangentToDual (I := I) (M := M) x om _]
  rw [Function.update_self, Function.update_self, Function.update_self, Function.update_self]
  simp only [tangentLinearMapToModel_apply, ContinuousLinearEquiv.symm_apply_apply]
  rw [show lieCorrectionZeroNEndo (I := I) g₀ g₁ g_bg x
      ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (w 0)) =
      PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x
          ((PDE.DeTurck.deTurckVF (I := I) g₁ g₀ : Π b : M, TangentSpace I b) x)
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (w 0))
        - PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x
            ((PDE.DeTurck.deTurckVF (I := I) g₁ g_bg : Π b : M, TangentSpace I b) x)
            ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (w 0))
        - deTurckVectorFieldCovariantDerivativeEndomorphism (I := I) g₁ g₀ x
            ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (w 0)) from by
    rw [lieCorrectionZeroNEndo]
    rw [sub_apply, sub_apply]]
  rw [show cotangentToDual (I := I) (x := x) om
      (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x
          ((PDE.DeTurck.deTurckVF (I := I) g₁ g₀ : Π b : M, TangentSpace I b) x)
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (w 0))
        - PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x
            ((PDE.DeTurck.deTurckVF (I := I) g₁ g_bg : Π b : M, TangentSpace I b) x)
            ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (w 0))
        - deTurckVectorFieldCovariantDerivativeEndomorphism (I := I) g₁ g₀ x
            ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (w 0))) =
      cotangentToDual (I := I) (x := x) om
        (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x
          ((PDE.DeTurck.deTurckVF (I := I) g₁ g₀ : Π b : M, TangentSpace I b) x)
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (w 0)))
      - cotangentToDual (I := I) (x := x) om
          (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x
            ((PDE.DeTurck.deTurckVF (I := I) g₁ g_bg : Π b : M, TangentSpace I b) x)
            ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (w 0)))
      - cotangentToDual (I := I) (x := x) om
          (deTurckVectorFieldCovariantDerivativeEndomorphism (I := I) g₁ g₀ x
            ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (w 0))) from by
    rw [show cotangentToDual (I := I) (x := x) om =
        (cotangentToDualLinear (I := I) (x := x) om : TangentSpace I x →ₗ[ℝ] ℝ) from rfl]
    rw [map_sub, map_sub]]

omit [NeZero (Module.finrank ℝ E)] in
theorem lieCorrectionZero_reindex_bounds (g₀ : SmoothRiemannianMetric I M) (r s : ℕ)
    (R : SmoothCcTensor g₀ r s) (σ : Equiv.Perm (Fin r)) (Λ : ℝ) (F : ℕ → ℝ) (amax : ℕ)
    (h0 : ∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ r s x (R.toSection x) ≤ Λ)
    (hF : ∀ i : ℕ, i ≤ amax →
      ∑ q ∈ Finset.range (i + 1), ‖iteratedCovGrad (I := I) g₀ r s q R‖ ^ 2 ≤ F i) :
    (∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ r s x
        ((reindexCoefficientInputSlots (I := I) (M := M) g₀ r s R σ).toSection x) ≤ Λ) ∧
    (∀ i : ℕ, i ≤ amax →
      ∑ q ∈ Finset.range (i + 1),
        ‖iteratedCovGrad (I := I) g₀ r s q
          (reindexCoefficientInputSlots (I := I) (M := M) g₀ r s R σ)‖ ^ 2 ≤ F i) := by
  constructor
  · intro x
    have h := riemannianFiberNormSq_iteratedCovGrad_reindexCoefficientInputSlots_eq (I := I) (M := M) g₀ r s R σ 0 x
    simp only [iteratedCovGrad_zero] at h
    exact le_of_eq_of_le h (h0 x)
  · intro i hi
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun q _ =>
      norm_sq_iteratedCovGrad_reindexCoefficientInputSlots_eq (I := I) (M := M) g₀ r s R σ q)) (hF i hi)

theorem lieCorrectionZero_vflat_bounds (g₀ gB : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ (Λ : ℝ) (F : ℕ → ℝ), 0 ≤ Λ ∧ (∀ i, 0 ≤ F i) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P) δ),
        (∀ j : ℕ, j ≤ a + 2 → ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ≤ R) →
        (∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ 0 1 x
            ((lieCorrectionZeroVFlat (I := I) (M := M) g₀ g₁ gB).toSection x) ≤ Λ) ∧
        (∀ i : ℕ, i ≤ a →
          ∑ q ∈ Finset.range (i + 1),
            ‖iteratedCovGrad (I := I) g₀ 0 1 q
              (lieCorrectionZeroVFlat (I := I) (M := M) g₀ g₁ gB)‖ ^ 2 ≤ F i) := by
  classical
  obtain ⟨Λdt, Fdt, hΛdt_nn, hFdt_nn, hdt⟩ :=
    lieCorrectionZero_pureDoubleTrace_bounds (I := I) (M := M) g₀ 1 a ha_super hR hδ₀
  obtain ⟨Λκ, Fκ, hΛκ_nn, hFκ_nn, hκ⟩ :=
    metricConnectionDifferenceLoweredCoefficient_jetL2_ballUniform g₀ gB a (by omega) R δ₀
  obtain ⟨C2, hC2_nn, hC2⟩ := exists_operatorFieldComposition_l2_tame g₀ 0 3 1
  refine ⟨Λdt * Λκ,
    fun i => ∑ q ∈ Finset.range (i + 1),
      diagonalGridGrowthFactor (E := E) q * (C2 q * (Λκ * Fdt q + Λdt * Fκ q)),
    mul_nonneg hΛdt_nn hΛκ_nn,
    fun i => Finset.sum_nonneg fun q _ => mul_nonneg (diagonalGridGrowthFactor_nonneg (E := E) q)
      (mul_nonneg (hC2_nn q) (add_nonneg (mul_nonneg hΛκ_nn (hFdt_nn q))
        (mul_nonneg hΛdt_nn (hFκ_nn q)))), ?_⟩
  intro g₁ P htie δ hδ_le hδ0 hδ hPball
  obtain ⟨hdt0, hdtL2⟩ := hdt g₁ P htie hδ_le hδ0 hδ hPball
  obtain ⟨hκ0, hκL2⟩ := hκ g₁ P htie hδ_le hδ0 hδ hPball
  exact OperatorFieldCompositionJetBound.sum_le g₀ 0 3 1 a
    (pureTrace g₀ g₁ 1) (metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g₀ g₁ gB)
    C2 hC2 Λdt Λκ Fdt Fκ hΛdt_nn hΛκ_nn hdt0 hκ0 hdtL2 hκL2

theorem lieCorrectionZero_iVField_bounds (g₀ gB : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ (Λ : ℝ) (F : ℕ → ℝ), 0 ≤ Λ ∧ (∀ i, 0 ≤ F i) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P) δ),
        (∀ j : ℕ, j ≤ a + 2 → ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ≤ R) →
        (∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ 2 1 x
            ((lieCorrectionZeroIVField (I := I) (M := M) g₀ g₁ gB).toSection x) ≤ Λ) ∧
        (∀ i : ℕ, i ≤ a →
          ∑ q ∈ Finset.range (i + 1),
            ‖iteratedCovGrad (I := I) g₀ 2 1 q
              (lieCorrectionZeroIVField (I := I) (M := M) g₀ g₁ gB)‖ ^ 2 ≤ F i) := by
  classical
  obtain ⟨Λdt, Fdt, hΛdt_nn, hFdt_nn, hdt⟩ :=
    lieCorrectionZero_pureDoubleTrace_bounds (I := I) (M := M) g₀ 1 a ha_super hR hδ₀
  obtain ⟨Λvf, Fvf, hΛvf_nn, hFvf_nn, hvf⟩ :=
    lieCorrectionZero_vflat_bounds (I := I) (M := M) g₀ gB a ha_super hR hδ₀
  obtain ⟨C2, hC2_nn, hC2⟩ := exists_operatorFieldComposition_l2_tame g₀ 2 3 1
  set fr2 : ℝ := (Module.finrank ℝ E : ℝ) ^ 2 with hfr2
  have hfr2_nn : 0 ≤ fr2 := by positivity
  refine ⟨Λdt * (fr2 * Λvf),
    fun i => ∑ q ∈ Finset.range (i + 1),
      diagonalGridGrowthFactor (E := E) q * (C2 q * ((fr2 * Λvf) * Fdt q + Λdt * (fr2 * Fvf q))),
    mul_nonneg hΛdt_nn (mul_nonneg hfr2_nn hΛvf_nn),
    fun i => Finset.sum_nonneg fun q _ => mul_nonneg (diagonalGridGrowthFactor_nonneg (E := E) q)
      (mul_nonneg (hC2_nn q) (add_nonneg
        (mul_nonneg (mul_nonneg hfr2_nn hΛvf_nn) (hFdt_nn q))
        (mul_nonneg hΛdt_nn (mul_nonneg hfr2_nn (hFvf_nn q))))), ?_⟩
  intro g₁ P htie δ hδ_le hδ0 hδ hPball
  obtain ⟨hdt0, hdtL2⟩ := hdt g₁ P htie hδ_le hδ0 hδ hPball
  obtain ⟨hvf0, hvfL2⟩ := hvf g₁ P htie hδ_le hδ0 hδ hPball
  obtain ⟨hre0, hreL2⟩ := lieCorrectionZero_reindex_bounds (I := I) (M := M) g₀ 3 1
    (pureTrace g₀ g₁ 1) lieCorrectionZeroIVPerm Λdt Fdt a hdt0 hdtL2
  obtain ⟨hse0, hseL2⟩ := slotExtendIter_fiber_and_jet_bounds g₀ 0 1 2
    (lieCorrectionZeroVFlat (I := I) (M := M) g₀ g₁ gB) Λvf Fvf a hvf0 hvfL2
  exact OperatorFieldCompositionJetBound.sum_le g₀ 2 3 1 a
    (reindexCoefficientInputSlots (I := I) (M := M) g₀ 3 1 (pureTrace g₀ g₁ 1) lieCorrectionZeroIVPerm)
    (slotExtendIter (I := I) (M := M) g₀ 0 1 2 (lieCorrectionZeroVFlat (I := I) (M := M) g₀ g₁ gB))
    C2 hC2 Λdt (fr2 * Λvf) Fdt (fun q => fr2 * Fvf q) hΛdt_nn
    (mul_nonneg hfr2_nn hΛvf_nn) hre0 hse0 hreL2 hseL2

theorem lieCorrectionZero_cdVField_bounds (g₀ gB : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ (Λ : ℝ) (F : ℕ → ℝ), 0 ≤ Λ ∧ (∀ i, 0 ≤ F i) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P) δ),
        (∀ j : ℕ, j ≤ a + 2 → ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ≤ R) →
        (∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ 1 1 x
            ((lieCorrectionZeroCdVField (I := I) (M := M) g₀ g₁ gB).toSection x) ≤ Λ) ∧
        (∀ i : ℕ, i ≤ a →
          ∑ q ∈ Finset.range (i + 1),
            ‖iteratedCovGrad (I := I) g₀ 1 1 q
              (lieCorrectionZeroCdVField (I := I) (M := M) g₀ g₁ gB)‖ ^ 2 ≤ F i) := by
  classical
  obtain ⟨Λiv, Fiv, hΛiv_nn, hFiv_nn, hiv⟩ :=
    lieCorrectionZero_iVField_bounds (I := I) (M := M) g₀ gB a ha_super hR hδ₀
  obtain ⟨Λcd, Fcd, hΛcd_nn, hFcd_nn, hcd⟩ :=
    _root_.DifferentialGeometry.Analysis.Sobolev.lieFirstOrder_connectionDifference_bounds (I := I) (M := M) g₀ a ha_super hR hδ₀
  obtain ⟨C2, hC2_nn, hC2⟩ := exists_operatorFieldComposition_l2_tame g₀ 1 2 1
  refine ⟨Λiv * Λcd,
    fun i => ∑ q ∈ Finset.range (i + 1),
      diagonalGridGrowthFactor (E := E) q * (C2 q * (Λcd * Fiv q + Λiv * Fcd q)),
    mul_nonneg hΛiv_nn hΛcd_nn,
    fun i => Finset.sum_nonneg fun q _ => mul_nonneg (diagonalGridGrowthFactor_nonneg (E := E) q)
      (mul_nonneg (hC2_nn q) (add_nonneg (mul_nonneg hΛcd_nn (hFiv_nn q))
        (mul_nonneg hΛiv_nn (hFcd_nn q)))), ?_⟩
  intro g₁ P htie δ hδ_le hδ0 hδ hPball
  obtain ⟨hiv0, hivL2⟩ := hiv g₁ P htie hδ_le hδ0 hδ hPball
  obtain ⟨hcd0, hcdL2⟩ := hcd g₁ P htie hδ_le hδ0 hδ hPball
  exact OperatorFieldCompositionJetBound.sum_le g₀ 1 2 1 a
    (lieCorrectionZeroIVField (I := I) (M := M) g₀ g₁ gB) (connectionDifferenceSection (I := I) g₁ g₀)
    C2 hC2 Λiv Λcd Fiv Fcd hΛiv_nn hΛcd_nn hiv0 hcd0 hivL2 hcdL2

omit [CompactSpace M] in
omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
lemma lieCorrectionZero_smul_bounds (g₀ : SmoothRiemannianMetric I M) (r s : ℕ)
    (c : ℝ) (F : SmoothCcTensor g₀ r s) (Λ : ℝ) (Fn : ℕ → ℝ) (amax : ℕ)
    (h0 : ∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ r s x (F.toSection x) ≤ Λ)
    (hF : ∀ i : ℕ, i ≤ amax →
      ∑ q ∈ Finset.range (i + 1), ‖iteratedCovGrad (I := I) g₀ r s q F‖ ^ 2 ≤ Fn i) :
    (∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ r s x ((c • F).toSection x) ≤
      c ^ 2 * Λ) ∧
    (∀ i : ℕ, i ≤ amax →
      ∑ q ∈ Finset.range (i + 1), ‖iteratedCovGrad (I := I) g₀ r s q (c • F)‖ ^ 2 ≤
      c ^ 2 * Fn i) := by
  have hc2 : (0 : ℝ) ≤ c ^ 2 := sq_nonneg c
  constructor
  · intro x
    rw [show (c • F).toSection x = c • (F.toSection x) from rfl]
    rw [DifferentialGeometry.TensorMetric.riemannianFiberNormSq_smul (I := I) (M := M) g₀ r s x c (F.toSection x)]
    exact mul_le_mul_of_nonneg_left (h0 x) hc2
  · intro i hi
    have hstep : ∀ q ∈ Finset.range (i + 1),
        ‖iteratedCovGrad (I := I) g₀ r s q (c • F)‖ ^ 2 =
        c ^ 2 * ‖iteratedCovGrad (I := I) g₀ r s q F‖ ^ 2 := by
      intro q _
      rw [iteratedCovGrad_smul (I := I) (M := M) g₀ r s q c F, norm_smul, Real.norm_eq_abs,
        mul_pow, sq_abs]
    rw [Finset.sum_congr rfl hstep, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hF i hi) hc2

omit [CompactSpace M] in
omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
lemma lieCorrectionZero_add_bounds (g₀ : SmoothRiemannianMetric I M) (r s : ℕ)
    (A B : SmoothCcTensor g₀ r s) (ΛA ΛB : ℝ) (FA FB : ℕ → ℝ) (amax : ℕ)
    (hA0 : ∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ r s x (A.toSection x) ≤ ΛA)
    (hB0 : ∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ r s x (B.toSection x) ≤ ΛB)
    (hFA : ∀ i : ℕ, i ≤ amax →
      ∑ q ∈ Finset.range (i + 1), ‖iteratedCovGrad (I := I) g₀ r s q A‖ ^ 2 ≤ FA i)
    (hFB : ∀ i : ℕ, i ≤ amax →
      ∑ q ∈ Finset.range (i + 1), ‖iteratedCovGrad (I := I) g₀ r s q B‖ ^ 2 ≤ FB i) :
    (∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ r s x ((A + B).toSection x) ≤
      2 * ΛA + 2 * ΛB) ∧
    (∀ i : ℕ, i ≤ amax →
      ∑ q ∈ Finset.range (i + 1), ‖iteratedCovGrad (I := I) g₀ r s q (A + B)‖ ^ 2 ≤
      2 * FA i + 2 * FB i) := by
  constructor
  · intro x
    refine le_trans (lieFirstOrder_riemannianFiberNormSq_toSection_add_le (I := I) (M := M) g₀ r s A B x) ?_
    have h1 := hA0 x
    have h2 := hB0 x
    linarith
  · intro i hi
    have hstep : ∀ q ∈ Finset.range (i + 1),
        ‖iteratedCovGrad (I := I) g₀ r s q (A + B)‖ ^ 2 ≤
        2 * ‖iteratedCovGrad (I := I) g₀ r s q A‖ ^ 2 +
          2 * ‖iteratedCovGrad (I := I) g₀ r s q B‖ ^ 2 :=
      fun q _ => lieFirstOrder_normSq_iteratedCovGrad_add_le (I := I) (M := M) g₀ r s q A B
    refine le_trans (Finset.sum_le_sum hstep) ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have h1 := mul_le_mul_of_nonneg_left (hFA i hi) (by norm_num : (0:ℝ) ≤ 2)
    have h2 := mul_le_mul_of_nonneg_left (hFB i hi) (by norm_num : (0:ℝ) ≤ 2)
    linarith

theorem lieCorrectionZero_vectorBundleField_bounds (g₀ : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ (Λ : ℝ) (F : ℕ → ℝ), 0 ≤ Λ ∧ (∀ i, 0 ≤ F i) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P) δ),
        (∀ j : ℕ, j ≤ a + 2 → ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ≤ R) →
        (∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ 2 2 x
            ((lieCorrectionZeroVectorBundleField (I := I) (M := M) g₀ g₁).toSection x) ≤ Λ) ∧
        (∀ i : ℕ, i ≤ a →
          ∑ q ∈ Finset.range (i + 1),
            ‖iteratedCovGrad (I := I) g₀ 2 2 q
              (lieCorrectionZeroVectorBundleField (I := I) (M := M) g₀ g₁)‖ ^ 2 ≤ F i) := by
  classical
  obtain ⟨Λdt2, Fdt2, hΛdt2_nn, hFdt2_nn, hdt2⟩ :=
    lieCorrectionZero_pureDoubleTrace_bounds (I := I) (M := M) g₀ 2 a ha_super hR hδ₀
  obtain ⟨Λκ, Fκ, hΛκ_nn, hFκ_nn, hκ⟩ :=
    metricConnectionDifferenceLoweredCoefficient_jetL2_ballUniform g₀ g₀ a (by omega) R δ₀
  obtain ⟨Λiv, Fiv, hΛiv_nn, hFiv_nn, hiv⟩ :=
    lieCorrectionZero_iVField_bounds (I := I) (M := M) g₀ g₀ a ha_super hR hδ₀
  obtain ⟨C2i, hC2i_nn, hC2i⟩ := exists_operatorFieldComposition_l2_tame g₀ 2 1 4
  obtain ⟨C2o, hC2o_nn, hC2o⟩ := exists_operatorFieldComposition_l2_tame g₀ 2 4 2
  set fr : ℝ := (Module.finrank ℝ E : ℝ) with hfr
  have hfr_nn : 0 ≤ fr := Nat.cast_nonneg _
  set ΛK : ℝ := fr ^ 1 * Λκ with hΛK
  have hΛK_nn : 0 ≤ ΛK := mul_nonneg (by positivity) hΛκ_nn
  set FK : ℕ → ℝ := fun q => fr ^ 1 * Fκ q with hFK
  have hFK_nn : ∀ q, 0 ≤ FK q := fun q => mul_nonneg (by positivity) (hFκ_nn q)
  set Λin : ℝ := ΛK * Λiv with hΛin
  have hΛin_nn : 0 ≤ Λin := mul_nonneg hΛK_nn hΛiv_nn
  set Fin' : ℕ → ℝ := fun i => ∑ q ∈ Finset.range (i + 1),
    diagonalGridGrowthFactor (E := E) q * (C2i q * (Λiv * FK q + ΛK * Fiv q)) with hFin'
  have hFin'_nn : ∀ i, 0 ≤ Fin' i := fun i =>
    Finset.sum_nonneg fun q _ => mul_nonneg (diagonalGridGrowthFactor_nonneg (E := E) q)
      (mul_nonneg (hC2i_nn q) (add_nonneg (mul_nonneg hΛiv_nn (hFK_nn q))
        (mul_nonneg hΛK_nn (hFiv_nn q))))
  refine ⟨(2 : ℝ) ^ 2 * (Λdt2 * Λin),
    fun i => (2 : ℝ) ^ 2 * ∑ q ∈ Finset.range (i + 1),
      diagonalGridGrowthFactor (E := E) q * (C2o q * (Λin * Fdt2 q + Λdt2 * Fin' q)),
    by positivity,
    fun i => mul_nonneg (by positivity)
      (Finset.sum_nonneg fun q _ => mul_nonneg (diagonalGridGrowthFactor_nonneg (E := E) q)
        (mul_nonneg (hC2o_nn q) (add_nonneg (mul_nonneg hΛin_nn (hFdt2_nn q))
          (mul_nonneg hΛdt2_nn (hFin'_nn q))))), ?_⟩
  intro g₁ P htie δ hδ_le hδ0 hδ hPball
  obtain ⟨hdt20, hdt2L2⟩ := hdt2 g₁ P htie hδ_le hδ0 hδ hPball
  obtain ⟨hκ0, hκL2⟩ := hκ g₁ P htie hδ_le hδ0 hδ hPball
  obtain ⟨hiv0, hivL2⟩ := hiv g₁ P htie hδ_le hδ0 hδ hPball
  obtain ⟨hK0, hKL2⟩ := slotExtendIter_fiber_and_jet_bounds g₀ 0 3 1
    (metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g₀ g₁ g₀) Λκ Fκ a hκ0 hκL2
  obtain ⟨hin0, hinL2⟩ := OperatorFieldCompositionJetBound.sum_le g₀ 2 1 4 a
    (slotExtendIter (I := I) (M := M) g₀ 0 3 1 (metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g₀ g₁ g₀))
    (lieCorrectionZeroIVField (I := I) (M := M) g₀ g₁ g₀)
    C2i hC2i ΛK Λiv FK Fiv hΛK_nn hΛiv_nn hK0 hiv0 hKL2 hivL2
  obtain ⟨htr0, htrL2⟩ := lieCorrectionZero_reindex_bounds (I := I) (M := M) g₀ 4 2
    (pureTrace g₀ g₁ 2) lieCorrectionZeroVectorBundleTracePermutation Λdt2 Fdt2 a hdt20 hdt2L2
  obtain ⟨hout0, houtL2⟩ := OperatorFieldCompositionJetBound.sum_le g₀ 2 4 2 a
    (reindexedPureTrace g₀ g₁ 2 lieCorrectionZeroVectorBundleTracePermutation)
    (ccOperatorFieldComp (I := I) (M := M) g₀ 2 1 4
      (slotExtendIter (I := I) (M := M) g₀ 0 3 1 (metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g₀ g₁ g₀))
      (lieCorrectionZeroIVField (I := I) (M := M) g₀ g₁ g₀))
    C2o hC2o Λdt2 Λin Fdt2 Fin' hΛdt2_nn hΛin_nn htr0 hin0 htrL2 hinL2
  obtain ⟨hs0, hsL2⟩ := lieCorrectionZero_smul_bounds (I := I) (M := M) g₀ 2 2 (2 : ℝ)
    (ccOperatorFieldComp (I := I) (M := M) g₀ 2 4 2 (reindexedPureTrace g₀ g₁ 2 lieCorrectionZeroVectorBundleTracePermutation)
      (ccOperatorFieldComp (I := I) (M := M) g₀ 2 1 4
        (slotExtendIter (I := I) (M := M) g₀ 0 3 1 (metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g₀ g₁ g₀))
        (lieCorrectionZeroIVField (I := I) (M := M) g₀ g₁ g₀)))
    (Λdt2 * Λin)
    (fun i => ∑ q ∈ Finset.range (i + 1),
      diagonalGridGrowthFactor (E := E) q * (C2o q * (Λin * Fdt2 q + Λdt2 * Fin' q)))
    a hout0 houtL2
  exact ⟨hs0, hsL2⟩

theorem lieCorrectionZero_amixHalf_bounds (g₀ g_bg : SmoothRiemannianMetric I M)
    (σlast : Equiv.Perm (Fin 4)) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ (Λ : ℝ) (F : ℕ → ℝ), 0 ≤ Λ ∧ (∀ i, 0 ≤ F i) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P) δ),
        (∀ j : ℕ, j ≤ a + 2 → ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ≤ R) →
        (∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ 2 2 x
            ((lieCorrectionZeroMixedConnectionHalfField (I := I) (M := M) g₀ g₁ g_bg σlast).toSection x) ≤ Λ) ∧
        (∀ i : ℕ, i ≤ a →
          ∑ q ∈ Finset.range (i + 1),
            ‖iteratedCovGrad (I := I) g₀ 2 2 q
              (lieCorrectionZeroMixedConnectionHalfField (I := I) (M := M) g₀ g₁ g_bg σlast)‖ ^ 2 ≤ F i) := by
  classical
  obtain ⟨Λdt2, Fdt2, hΛdt2_nn, hFdt2_nn, hdt2⟩ :=
    lieCorrectionZero_pureDoubleTrace_bounds (I := I) (M := M) g₀ 2 a ha_super hR hδ₀
  obtain ⟨Λdt3, Fdt3, hΛdt3_nn, hFdt3_nn, hdt3⟩ :=
    lieCorrectionZero_pureDoubleTrace_bounds (I := I) (M := M) g₀ 3 a ha_super hR hδ₀
  obtain ⟨Λdt4, Fdt4, hΛdt4_nn, hFdt4_nn, hdt4⟩ :=
    lieCorrectionZero_pureDoubleTrace_bounds (I := I) (M := M) g₀ 4 a ha_super hR hδ₀
  obtain ⟨Λκ0, Fκ0, hΛκ0_nn, hFκ0_nn, hκ0f⟩ :=
    metricConnectionDifferenceLoweredCoefficient_jetL2_ballUniform g₀ g₀ a (by omega) R δ₀
  obtain ⟨Λκb, Fκb, hΛκb_nn, hFκb_nn, hκbf⟩ :=
    metricConnectionDifferenceLoweredCoefficient_jetL2_ballUniform g₀ g_bg a (by omega) R δ₀
  obtain ⟨C2a, hC2a_nn, hC2a⟩ := exists_operatorFieldComposition_l2_tame g₀ 2 5 3
  obtain ⟨C2b, hC2b_nn, hC2b⟩ := exists_operatorFieldComposition_l2_tame g₀ 2 3 6
  obtain ⟨C2c, hC2c_nn, hC2c⟩ := exists_operatorFieldComposition_l2_tame g₀ 2 6 4
  obtain ⟨C2d, hC2d_nn, hC2d⟩ := exists_operatorFieldComposition_l2_tame g₀ 2 4 2
  set fr : ℝ := (Module.finrank ℝ E : ℝ) with hfr
  set ΛK0 : ℝ := fr ^ 2 * Λκ0 with hΛK0
  have hΛK0_nn : 0 ≤ ΛK0 := mul_nonneg (by positivity) hΛκ0_nn
  set FK0 : ℕ → ℝ := fun q => fr ^ 2 * Fκ0 q with hFK0
  have hFK0_nn : ∀ q, 0 ≤ FK0 q := fun q => mul_nonneg (by positivity) (hFκ0_nn q)
  set ΛKb : ℝ := fr ^ 3 * Λκb with hΛKb
  have hΛKb_nn : 0 ≤ ΛKb := mul_nonneg (by positivity) hΛκb_nn
  set FKb : ℕ → ℝ := fun q => fr ^ 3 * Fκb q with hFKb
  have hFKb_nn : ∀ q, 0 ≤ FKb q := fun q => mul_nonneg (by positivity) (hFκb_nn q)
  set Λ1 : ℝ := Λdt3 * ΛK0 with hΛ1
  have hΛ1_nn : 0 ≤ Λ1 := mul_nonneg hΛdt3_nn hΛK0_nn
  set F1 : ℕ → ℝ := fun i => ∑ q ∈ Finset.range (i + 1),
    diagonalGridGrowthFactor (E := E) q * (C2a q * (ΛK0 * Fdt3 q + Λdt3 * FK0 q)) with hF1
  have hF1_nn : ∀ i, 0 ≤ F1 i := fun i =>
    Finset.sum_nonneg fun q _ => mul_nonneg (diagonalGridGrowthFactor_nonneg (E := E) q)
      (mul_nonneg (hC2a_nn q) (add_nonneg (mul_nonneg hΛK0_nn (hFdt3_nn q))
        (mul_nonneg hΛdt3_nn (hFK0_nn q))))
  set Λ2 : ℝ := ΛKb * Λ1 with hΛ2
  have hΛ2_nn : 0 ≤ Λ2 := mul_nonneg hΛKb_nn hΛ1_nn
  set F2 : ℕ → ℝ := fun i => ∑ q ∈ Finset.range (i + 1),
    diagonalGridGrowthFactor (E := E) q * (C2b q * (Λ1 * FKb q + ΛKb * F1 q)) with hF2
  have hF2_nn : ∀ i, 0 ≤ F2 i := fun i =>
    Finset.sum_nonneg fun q _ => mul_nonneg (diagonalGridGrowthFactor_nonneg (E := E) q)
      (mul_nonneg (hC2b_nn q) (add_nonneg (mul_nonneg hΛ1_nn (hFKb_nn q))
        (mul_nonneg hΛKb_nn (hF1_nn q))))
  set Λ3 : ℝ := Λdt4 * Λ2 with hΛ3
  have hΛ3_nn : 0 ≤ Λ3 := mul_nonneg hΛdt4_nn hΛ2_nn
  set F3 : ℕ → ℝ := fun i => ∑ q ∈ Finset.range (i + 1),
    diagonalGridGrowthFactor (E := E) q * (C2c q * (Λ2 * Fdt4 q + Λdt4 * F2 q)) with hF3
  have hF3_nn : ∀ i, 0 ≤ F3 i := fun i =>
    Finset.sum_nonneg fun q _ => mul_nonneg (diagonalGridGrowthFactor_nonneg (E := E) q)
      (mul_nonneg (hC2c_nn q) (add_nonneg (mul_nonneg hΛ2_nn (hFdt4_nn q))
        (mul_nonneg hΛdt4_nn (hF2_nn q))))
  refine ⟨Λdt2 * Λ3,
    fun i => ∑ q ∈ Finset.range (i + 1),
      diagonalGridGrowthFactor (E := E) q * (C2d q * (Λ3 * Fdt2 q + Λdt2 * F3 q)),
    mul_nonneg hΛdt2_nn hΛ3_nn,
    fun i => Finset.sum_nonneg fun q _ => mul_nonneg (diagonalGridGrowthFactor_nonneg (E := E) q)
      (mul_nonneg (hC2d_nn q) (add_nonneg (mul_nonneg hΛ3_nn (hFdt2_nn q))
        (mul_nonneg hΛdt2_nn (hF3_nn q)))), ?_⟩
  intro g₁ P htie δ hδ_le hδ0 hδ hPball
  obtain ⟨hdt20, hdt2L2⟩ := hdt2 g₁ P htie hδ_le hδ0 hδ hPball
  obtain ⟨hdt30, hdt3L2⟩ := hdt3 g₁ P htie hδ_le hδ0 hδ hPball
  obtain ⟨hdt40, hdt4L2⟩ := hdt4 g₁ P htie hδ_le hδ0 hδ hPball
  obtain ⟨hκ00, hκ0L2⟩ := hκ0f g₁ P htie hδ_le hδ0 hδ hPball
  obtain ⟨hκb0, hκbL2⟩ := hκbf g₁ P htie hδ_le hδ0 hδ hPball
  obtain ⟨hK00, hK0L2⟩ := slotExtendIter_fiber_and_jet_bounds g₀ 0 3 2
    (metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g₀ g₁ g₀) Λκ0 Fκ0 a hκ00 hκ0L2
  obtain ⟨hKb0, hKbL2⟩ := slotExtendIter_fiber_and_jet_bounds g₀ 0 3 3
    (metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g₀ g₁ g_bg) Λκb Fκb a hκb0 hκbL2
  obtain ⟨htr30, htr3L2⟩ := lieCorrectionZero_reindex_bounds (I := I) (M := M) g₀ 5 3
    (pureTrace g₀ g₁ 3) lieCorrectionZeroMixedConnectionPermutationCycleZeroOneFour Λdt3 Fdt3 a hdt30 hdt3L2
  obtain ⟨h10, h1L2⟩ := OperatorFieldCompositionJetBound.sum_le g₀ 2 5 3 a
    (reindexedPureTrace g₀ g₁ 3 lieCorrectionZeroMixedConnectionPermutationCycleZeroOneFour)
    (slotExtendIter (I := I) (M := M) g₀ 0 3 2 (metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g₀ g₁ g₀))
    C2a hC2a Λdt3 ΛK0 Fdt3 FK0 hΛdt3_nn hΛK0_nn htr30 hK00 htr3L2 hK0L2
  obtain ⟨h20, h2L2⟩ := OperatorFieldCompositionJetBound.sum_le g₀ 2 3 6 a
    (slotExtendIter (I := I) (M := M) g₀ 0 3 3 (metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g₀ g₁ g_bg))
    (ccOperatorFieldComp (I := I) (M := M) g₀ 2 5 3
      (reindexedPureTrace g₀ g₁ 3 lieCorrectionZeroMixedConnectionPermutationCycleZeroOneFour)
      (slotExtendIter (I := I) (M := M) g₀ 0 3 2 (metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g₀ g₁ g₀)))
    C2b hC2b ΛKb Λ1 FKb F1 hΛKb_nn hΛ1_nn hKb0 h10 hKbL2 h1L2
  obtain ⟨htr40, htr4L2⟩ := lieCorrectionZero_reindex_bounds (I := I) (M := M) g₀ 6 4
    (pureTrace g₀ g₁ 4) lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoThreeOne Λdt4 Fdt4 a hdt40 hdt4L2
  obtain ⟨h30, h3L2⟩ := OperatorFieldCompositionJetBound.sum_le g₀ 2 6 4 a
    (reindexedPureTrace g₀ g₁ 4 lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoThreeOne)
    (ccOperatorFieldComp (I := I) (M := M) g₀ 2 3 6
      (slotExtendIter (I := I) (M := M) g₀ 0 3 3 (metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g₀ g₁ g_bg))
      (ccOperatorFieldComp (I := I) (M := M) g₀ 2 5 3
        (reindexedPureTrace g₀ g₁ 3 lieCorrectionZeroMixedConnectionPermutationCycleZeroOneFour)
        (slotExtendIter (I := I) (M := M) g₀ 0 3 2 (metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g₀ g₁ g₀))))
    C2c hC2c Λdt4 Λ2 Fdt4 F2 hΛdt4_nn hΛ2_nn htr40 h20 htr4L2 h2L2
  obtain ⟨htr20, htr2L2⟩ := lieCorrectionZero_reindex_bounds (I := I) (M := M) g₀ 4 2
    (pureTrace g₀ g₁ 2) σlast Λdt2 Fdt2 a hdt20 hdt2L2
  exact OperatorFieldCompositionJetBound.sum_le g₀ 2 4 2 a
    (reindexedPureTrace g₀ g₁ 2 σlast)
    (ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 4
      (reindexedPureTrace g₀ g₁ 4 lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoThreeOne)
      (ccOperatorFieldComp (I := I) (M := M) g₀ 2 3 6
        (slotExtendIter (I := I) (M := M) g₀ 0 3 3 (metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g₀ g₁ g_bg))
        (ccOperatorFieldComp (I := I) (M := M) g₀ 2 5 3
          (reindexedPureTrace g₀ g₁ 3 lieCorrectionZeroMixedConnectionPermutationCycleZeroOneFour)
          (slotExtendIter (I := I) (M := M) g₀ 0 3 2
            (metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g₀ g₁ g₀)))))
    C2d hC2d Λdt2 Λ3 Fdt2 F3 hΛdt2_nn hΛ3_nn htr20 h30 htr2L2 h3L2

theorem lieCorrectionZero_amixField_bounds (g₀ g_bg : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ (Λ : ℝ) (F : ℕ → ℝ), 0 ≤ Λ ∧ (∀ i, 0 ≤ F i) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P) δ),
        (∀ j : ℕ, j ≤ a + 2 → ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ≤ R) →
        (∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ 2 2 x
            ((lieCorrectionZeroMixedConnectionField (I := I) (M := M) g₀ g₁ g_bg).toSection x) ≤ Λ) ∧
        (∀ i : ℕ, i ≤ a →
          ∑ q ∈ Finset.range (i + 1),
            ‖iteratedCovGrad (I := I) g₀ 2 2 q
              (lieCorrectionZeroMixedConnectionField (I := I) (M := M) g₀ g₁ g_bg)‖ ^ 2 ≤ F i) := by
  classical
  obtain ⟨ΛhA, FhA, hΛhA_nn, hFhA_nn, hhA⟩ :=
    lieCorrectionZero_amixHalf_bounds (I := I) (M := M) g₀ g_bg lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne a ha_super hR hδ₀
  obtain ⟨ΛhB, FhB, hΛhB_nn, hFhB_nn, hhB⟩ :=
    lieCorrectionZero_amixHalf_bounds (I := I) (M := M) g₀ g_bg (lieCorrectionZeroSwapOutPerm * lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne)
      a ha_super hR hδ₀
  refine ⟨(2 : ℝ) ^ 2 * (2 * ΛhA + 2 * ΛhB),
    fun i => (2 : ℝ) ^ 2 * (2 * FhA i + 2 * FhB i),
    by positivity,
    fun i => by
      have := hFhA_nn i
      have := hFhB_nn i
      positivity, ?_⟩
  intro g₁ P htie δ hδ_le hδ0 hδ hPball
  obtain ⟨hA0, hAL2⟩ := hhA g₁ P htie hδ_le hδ0 hδ hPball
  obtain ⟨hB0, hBL2⟩ := hhB g₁ P htie hδ_le hδ0 hδ hPball
  obtain ⟨hadd0, haddL2⟩ := lieCorrectionZero_add_bounds (I := I) (M := M) g₀ 2 2
    (lieCorrectionZeroMixedConnectionHalfField (I := I) (M := M) g₀ g₁ g_bg lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne)
    (lieCorrectionZeroMixedConnectionHalfField (I := I) (M := M) g₀ g₁ g_bg (lieCorrectionZeroSwapOutPerm * lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne))
    ΛhA ΛhB FhA FhB a hA0 hB0 hAL2 hBL2
  exact lieCorrectionZero_smul_bounds (I := I) (M := M) g₀ 2 2 (2 : ℝ)
    (lieCorrectionZeroMixedConnectionHalfField (I := I) (M := M) g₀ g₁ g_bg lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne
      + lieCorrectionZeroMixedConnectionHalfField (I := I) (M := M) g₀ g₁ g_bg (lieCorrectionZeroSwapOutPerm * lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne))
    (2 * ΛhA + 2 * ΛhB) (fun i => 2 * FhA i + 2 * FhB i) a hadd0 haddL2

theorem lieCorrectionZero_riemannField_bounds (g₀ : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ (Λ : ℝ) (F : ℕ → ℝ), 0 ≤ Λ ∧ (∀ i, 0 ≤ F i) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P) δ),
        (∀ j : ℕ, j ≤ a + 2 → ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ≤ R) →
        (∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ 2 2 x
            ((lieCorrectionZeroRiemannField (I := I) (M := M) g₀ g₁).toSection x) ≤ Λ) ∧
        (∀ i : ℕ, i ≤ a →
          ∑ q ∈ Finset.range (i + 1),
            ‖iteratedCovGrad (I := I) g₀ 2 2 q
              (lieCorrectionZeroRiemannField (I := I) (M := M) g₀ g₁)‖ ^ 2 ≤ F i) := by
  classical
  obtain ⟨Λdt2, Fdt2, hΛdt2_nn, hFdt2_nn, hdt2⟩ :=
    lieCorrectionZero_pureDoubleTrace_bounds (I := I) (M := M) g₀ 2 a ha_super hR hδ₀
  obtain ⟨Λrr, hΛrr_nn, hΛrr⟩ :=
    exists_bound_riemannianFiberNormSq_smoothCcTensor (I := I) (M := M) g₀ 2 4
      (lieCorrectionZeroRiemRestField (I := I) (M := M) g₀)
  set Frr : ℕ → ℝ := fun i => ∑ q ∈ Finset.range (i + 1),
    ‖iteratedCovGrad (I := I) g₀ 2 4 q (lieCorrectionZeroRiemRestField (I := I) (M := M) g₀)‖ ^ 2 with hFrr
  have hFrr_nn : ∀ i, 0 ≤ Frr i := fun i => Finset.sum_nonneg fun q _ => sq_nonneg _
  obtain ⟨C2, hC2_nn, hC2⟩ := exists_operatorFieldComposition_l2_tame g₀ 2 4 2
  refine ⟨(-1 : ℝ) ^ 2 * (Λdt2 * Λrr),
    fun i => (-1 : ℝ) ^ 2 * ∑ q ∈ Finset.range (i + 1),
      diagonalGridGrowthFactor (E := E) q * (C2 q * (Λrr * Fdt2 q + Λdt2 * Frr q)),
    by positivity,
    fun i => mul_nonneg (by positivity)
      (Finset.sum_nonneg fun q _ => mul_nonneg (diagonalGridGrowthFactor_nonneg (E := E) q)
        (mul_nonneg (hC2_nn q) (add_nonneg (mul_nonneg hΛrr_nn (hFdt2_nn q))
          (mul_nonneg hΛdt2_nn (hFrr_nn q))))), ?_⟩
  intro g₁ P htie δ hδ_le hδ0 hδ hPball
  obtain ⟨hdt20, hdt2L2⟩ := hdt2 g₁ P htie hδ_le hδ0 hδ hPball
  obtain ⟨htr0, htrL2⟩ := lieCorrectionZero_reindex_bounds (I := I) (M := M) g₀ 4 2
    (pureTrace g₀ g₁ 2) lieCorrectionZeroRiemPerm2 Λdt2 Fdt2 a hdt20 hdt2L2
  obtain ⟨hcomp0, hcompL2⟩ := OperatorFieldCompositionJetBound.sum_le g₀ 2 4 2 a
    (reindexedPureTrace g₀ g₁ 2 lieCorrectionZeroRiemPerm2) (lieCorrectionZeroRiemRestField (I := I) (M := M) g₀)
    C2 hC2 Λdt2 Λrr Fdt2 Frr hΛdt2_nn hΛrr_nn htr0 hΛrr htrL2 (fun i _ => le_rfl)
  exact lieCorrectionZero_smul_bounds (I := I) (M := M) g₀ 2 2 (-1 : ℝ)
    (ccOperatorFieldComp (I := I) (M := M) g₀ 2 4 2
      (reindexedPureTrace g₀ g₁ 2 lieCorrectionZeroRiemPerm2)
      (lieCorrectionZeroRiemRestField (I := I) (M := M) g₀))
    (Λdt2 * Λrr)
    (fun i => ∑ q ∈ Finset.range (i + 1),
      diagonalGridGrowthFactor (E := E) q * (C2 q * (Λrr * Fdt2 q + Λdt2 * Frr q)))
    a hcomp0 hcompL2

omit [NeZero (Module.finrank ℝ E)] in
lemma lieCorrectionZero_normSq_iteratedCovGrad_bothCongr_eq (g₀ : SmoothRiemannianMetric I M) (r s : ℕ)
    (σ' : Equiv.Perm (Fin r)) (σ : Equiv.Perm (Fin s)) (R : SmoothCcTensor g₀ r s) (q : ℕ) :
    ‖iteratedCovGrad (I := I) g₀ r s q
        (reindexCoefficientInputSlots (I := I) (M := M) g₀ r s
          (rsDomDomCongrSection (I := I) (M := M) g₀ r s σ R) σ')‖ ^ 2 =
      ‖iteratedCovGrad (I := I) g₀ r s q R‖ ^ 2 := by
  rw [_root_.DifferentialGeometry.Analysis.Sobolev.lieFirstOrder_normSq_eq_integral, _root_.DifferentialGeometry.Analysis.Sobolev.lieFirstOrder_normSq_eq_integral]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  exact riemannianFiberNormSq_iteratedCovGrad_rsDomDomCongr_both_eq (I := I) (M := M) g₀ r s σ' σ R q x

theorem lieCorrectionZeroField_metricPerturbationPath_jetL2_perOrder_ballUniform
    (g₀ g_bg : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ P : ℕ → ℝ, (∀ i, 0 ≤ P i) ∧
      ∀ (T T' : SmoothCcTensor g₀ 0 2)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀)
        (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
        {δ' : ℝ} (_hδ'_le : δ' ≤ δ₀)
        (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ'),
        (∀ j : ℕ, j ≤ a + 2 → ‖iteratedCovGrad (I := I) g₀ 0 2 j T‖ ≤ R) →
        (∀ j : ℕ, j ≤ a + 2 → ‖iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ≤ R) →
        ∀ (i : ℕ), i ≤ a → ∀ (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 →
          ‖iteratedCovGrad (I := I) g₀ 2 2 i
              (lieCorrectionZeroField (I := I) (M := M) g₀
                (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg)‖ ^ 2 ≤ P i := by
  classical
  set δ₁ : ℝ := max δ₀ 0 with hδ₁_def
  have hδ₁_nn : 0 ≤ δ₁ := le_max_right _ _
  have hδ₁_lt : δ₁ < 1 := max_lt hδ₀ one_pos
  obtain ⟨Λvb, Fvb, hΛvb_nn, hFvb_nn, hvb⟩ :=
    lieCorrectionZero_vectorBundleField_bounds (I := I) (M := M) g₀ a ha_super hR hδ₁_lt
  obtain ⟨Λam, Fam, hΛam_nn, hFam_nn, ham⟩ :=
    lieCorrectionZero_amixField_bounds (I := I) (M := M) g₀ g_bg a ha_super hR hδ₁_lt
  obtain ⟨Λri, Fri, hΛri_nn, hFri_nn, hri⟩ :=
    lieCorrectionZero_riemannField_bounds (I := I) (M := M) g₀ a ha_super hR hδ₁_lt
  obtain ⟨Λc0, Fc0, hΛc0_nn, hFc0_nn, hc0⟩ :=
    lieCorrectionZero_cdVField_bounds (I := I) (M := M) g₀ g₀ a ha_super hR hδ₁_lt
  obtain ⟨Λcb, Fcb, hΛcb_nn, hFcb_nn, hcb⟩ :=
    lieCorrectionZero_cdVField_bounds (I := I) (M := M) g₀ g_bg a ha_super hR hδ₁_lt
  obtain ⟨PW, hPW_nn, hPW⟩ :=
    deTurckVectorFieldCovariantDerivativeEndomorphismInsert_path_iteratedCovGrad_norm_sq_bound
      (I := I) (M := M) g₀ g₀ a ha_super hR hδ₀
  set fr : ℝ := (Module.finrank ℝ E : ℝ) with hfr
  have hfr_nn : 0 ≤ fr := Nat.cast_nonneg _
  refine ⟨fun i => 8 * (4 * (fr * (4 * Fc0 i + 4 * Fcb i + 2 * PW i)))
      + 8 * Fvb i + 4 * Fam i + 2 * Fri i,
    fun i => by
      have h1 := hFc0_nn i
      have h2 := hFcb_nn i
      have h3 := hPW_nn i
      have h4 := hFvb_nn i
      have h5 := hFam_nn i
      have h6 := hFri_nn i
      have hin : 0 ≤ fr * (4 * Fc0 i + 4 * Fcb i + 2 * PW i) := by positivity
      linarith, ?_⟩
  intro T T' δ hδ_le hδ δ' hδ'_le hδ' hTball hT'ball i hi s hs
  have hs0 : (0 : ℝ) ≤ s := hs.1
  have hs1 : s ≤ 1 := hs.2
  have h1ms : (0 : ℝ) ≤ 1 - s := by linarith
  set g₁ : SmoothRiemannianMetric I M := metricPerturbationPath (I := I) g₀ T T' hδ hδ' s with hg₁_def
  set Pc : SmoothCcTensor g₀ 0 2 := convexPerturbation (I := I) g₀ T T' s with hPc_def
  have hδ_lt : δ < 1 := lt_of_le_of_lt hδ_le hδ₀
  have hδ'_lt : δ' < 1 := lt_of_le_of_lt hδ'_le hδ₀
  have hδs_raw : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ Pc)
      (|1 - s| * δ' + |s| * δ) := by
    rw [hPc_def]
    exact convexPerturbation_gFibreOpBound_abs (I := I) g₀ T T' hδ hδ' s
  set δP : ℝ := max (|1 - s| * δ' + |s| * δ) 0 with hδP_def
  have hδP_nn : 0 ≤ δP := le_max_right _ _
  have hδP_bound : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ Pc)
    δP :=
    metricCauchySchwarzBound_mono (I := I) (M := M) g₀ _ (le_max_left _ _) hδs_raw
  have hδP_le : δP ≤ δ₁ := by
    refine max_le ?_ hδ₁_nn
    rw [abs_of_nonneg h1ms, abs_of_nonneg hs0]
    have h1 : δ' ≤ δ₁ := le_trans hδ'_le (le_max_left _ _)
    have h2 : δ ≤ δ₁ := le_trans hδ_le (le_max_left _ _)
    nlinarith only [hs0, hs1, h1, h2]
  have htie : ∀ (y : M) (v w : TangentSpace I y),
      g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ Pc y v w := by
    intro y v w
    rw [hg₁_def, hPc_def]
    exact metricPerturbationPath_inner_of_mem (I := I) g₀ T T' hδ hδ'
      (Icc_subset_metricPerturbationPathDomain hδ_lt hδ'_lt hs) y v w
  have hPball : ∀ j : ℕ, j ≤ a + 2 →
      ‖iteratedCovGrad (I := I) g₀ 0 2 j Pc‖ ≤ R := by
    intro j hj
    have heq : iteratedCovGrad (I := I) g₀ 0 2 j Pc
        = (1 - s) • iteratedCovGrad (I := I) g₀ 0 2 j T'
          + s • iteratedCovGrad (I := I) g₀ 0 2 j T := by
      rw [hPc_def]
      rw [show convexPerturbation (I := I) g₀ T T' s = (1 - s) • T' + s • T from rfl,
        iteratedCovGrad_add, iteratedCovGrad_smul, iteratedCovGrad_smul]
    rw [heq]
    calc ‖(1 - s) • iteratedCovGrad (I := I) g₀ 0 2 j T'
            + s • iteratedCovGrad (I := I) g₀ 0 2 j T‖
        ≤ ‖(1 - s) • iteratedCovGrad (I := I) g₀ 0 2 j T'‖
            + ‖s • iteratedCovGrad (I := I) g₀ 0 2 j T‖ := norm_add_le _ _
      _ = (1 - s) * ‖iteratedCovGrad (I := I) g₀ 0 2 j T'‖
            + s * ‖iteratedCovGrad (I := I) g₀ 0 2 j T‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg h1ms, abs_of_nonneg hs0]
      _ ≤ (1 - s) * R + s * R :=
          add_le_add (mul_le_mul_of_nonneg_left (hT'ball j hj) h1ms)
            (mul_le_mul_of_nonneg_left (hTball j hj) hs0)
      _ = R := by ring
  obtain ⟨hvb0, hvbL2⟩ := hvb g₁ Pc htie hδP_le hδP_nn hδP_bound hPball
  obtain ⟨ham0, hamL2⟩ := ham g₁ Pc htie hδP_le hδP_nn hδP_bound hPball
  obtain ⟨hri0, hriL2⟩ := hri g₁ Pc htie hδP_le hδP_nn hδP_bound hPball
  obtain ⟨hc00, hc0L2⟩ := hc0 g₁ Pc htie hδP_le hδP_nn hδP_bound hPball
  obtain ⟨hcb0, hcbL2⟩ := hcb g₁ Pc htie hδP_le hδP_nn hδP_bound hPball
  have hWi : ‖iteratedCovGrad (I := I) g₀ 1 1 i
      (DifferentialGeometry.PDE.RicciFlow.deTurckVectorFieldCovariantDerivativeEndomorphismInsert
        (I := I) (M := M) g₀ g₁ g₀)‖ ^ 2 ≤ PW i := by
    rw [hg₁_def]
    exact hPW T T' hδ_le hδ hδ'_le hδ' hTball hT'ball i hi s hs
  have hdecomp := lieCorrectionZero_total_decomp (I := I) (M := M) g₀ g₁ g_bg
  have hsplit : ‖iteratedCovGrad (I := I) g₀ 2 2 i
      (lieCorrectionZeroField (I := I) (M := M) g₀ g₁ g_bg)‖ ^ 2 ≤
      8 * ‖iteratedCovGrad (I := I) g₀ 2 2 i
        (lieCorrectionZeroInsertionField (I := I) (M := M) g₀ g₁ g_bg)‖ ^ 2 +
      8 * ‖iteratedCovGrad (I := I) g₀ 2 2 i (lieCorrectionZeroVectorBundleField (I := I) (M := M) g₀ g₁)‖ ^ 2 +
      4 * ‖iteratedCovGrad (I := I) g₀ 2 2 i
        (lieCorrectionZeroMixedConnectionField (I := I) (M := M) g₀ g₁ g_bg)‖ ^ 2 +
      2 * ‖iteratedCovGrad (I := I) g₀ 2 2 i (lieCorrectionZeroRiemannField (I := I) (M := M) g₀ g₁)‖ ^ 2 := by
    rw [hdecomp]
    have k1 := lieFirstOrder_normSq_iteratedCovGrad_add_le (I := I) (M := M) g₀ 2 2 i
      (lieCorrectionZeroInsertionField (I := I) (M := M) g₀ g₁ g_bg + lieCorrectionZeroVectorBundleField (I := I) (M := M) g₀ g₁
        + lieCorrectionZeroMixedConnectionField (I := I) (M := M) g₀ g₁ g_bg)
      (lieCorrectionZeroRiemannField (I := I) (M := M) g₀ g₁)
    have k2 := lieFirstOrder_normSq_iteratedCovGrad_add_le (I := I) (M := M) g₀ 2 2 i
      (lieCorrectionZeroInsertionField (I := I) (M := M) g₀ g₁ g_bg + lieCorrectionZeroVectorBundleField (I := I) (M := M) g₀ g₁)
      (lieCorrectionZeroMixedConnectionField (I := I) (M := M) g₀ g₁ g_bg)
    have k3 := lieFirstOrder_normSq_iteratedCovGrad_add_le (I := I) (M := M) g₀ 2 2 i
      (lieCorrectionZeroInsertionField (I := I) (M := M) g₀ g₁ g_bg) (lieCorrectionZeroVectorBundleField (I := I) (M := M) g₀ g₁)
    linarith [k1, k2, k3]
  have hIns : ‖iteratedCovGrad (I := I) g₀ 2 2 i
      (lieCorrectionZeroInsertionField (I := I) (M := M) g₀ g₁ g_bg)‖ ^ 2 ≤
      4 * (fr * (4 * Fc0 i + 4 * Fcb i + 2 * PW i)) := by
    have hswapEq : ‖iteratedCovGrad (I := I) g₀ 2 2 i
        (reindexCoefficientInputSlots (I := I) (M := M) g₀ 2 2
          (rsDomDomCongrSection (I := I) (M := M) g₀ 2 2 (Equiv.swap (0 : Fin 2) 1)
            (slotInsertEndoCc (I := I) (M := M) g₀ 1
              (lieCorrectionZeroNEndoSec (I := I) (M := M) g₀ g₁ g_bg)))
          (Equiv.swap (0 : Fin 2) 1))‖ ^ 2 =
        ‖iteratedCovGrad (I := I) g₀ 2 2 i
          (slotInsertEndoCc (I := I) (M := M) g₀ 1
            (lieCorrectionZeroNEndoSec (I := I) (M := M) g₀ g₁ g_bg))‖ ^ 2 :=
      lieCorrectionZero_normSq_iteratedCovGrad_bothCongr_eq (I := I) (M := M) g₀ 2 2
        (Equiv.swap (0 : Fin 2) 1) (Equiv.swap (0 : Fin 2) 1)
        (slotInsertEndoCc (I := I) (M := M) g₀ 1
          (lieCorrectionZeroNEndoSec (I := I) (M := M) g₀ g₁ g_bg)) i
    have hsplitI := lieFirstOrder_normSq_iteratedCovGrad_add_le (I := I) (M := M) g₀ 2 2 i
      (slotInsertEndoCc (I := I) (M := M) g₀ 1 (lieCorrectionZeroNEndoSec (I := I) (M := M) g₀ g₁ g_bg))
      (reindexCoefficientInputSlots (I := I) (M := M) g₀ 2 2
        (rsDomDomCongrSection (I := I) (M := M) g₀ 2 2 (Equiv.swap (0 : Fin 2) 1)
          (slotInsertEndoCc (I := I) (M := M) g₀ 1
            (lieCorrectionZeroNEndoSec (I := I) (M := M) g₀ g₁ g_bg)))
        (Equiv.swap (0 : Fin 2) 1))
    have hle_endo : ‖iteratedCovGrad (I := I) g₀ 2 2 i
        (slotInsertEndoCc (I := I) (M := M) g₀ 1
          (lieCorrectionZeroNEndoSec (I := I) (M := M) g₀ g₁ g_bg))‖ ^ 2 ≤
        fr * ‖iteratedCovGrad (I := I) g₀ 1 1 i
          (slotInsertEndoCc (I := I) (M := M) g₀ 0
            (lieCorrectionZeroNEndoSec (I := I) (M := M) g₀ g₁ g_bg))‖ ^ 2 := by
      simpa only [fr, pow_one] using
        iteratedCovGrad_slotInsertEndoCc_normSq_le g₀ 1 i (lieCorrectionZeroNEndoSec g₀ g₁ g_bg)
    have hzero : ‖iteratedCovGrad (I := I) g₀ 1 1 i
        (slotInsertEndoCc (I := I) (M := M) g₀ 0
          (lieCorrectionZeroNEndoSec (I := I) (M := M) g₀ g₁ g_bg))‖ ^ 2 ≤
        4 * Fc0 i + 4 * Fcb i + 2 * PW i := by
      rw [lieCorrectionZero_NEndoIns_decomp (I := I) (M := M) g₀ g₁ g_bg]
      have k1 := lieCorrectionZero_normSq_iteratedCovGrad_sub_le (I := I) (M := M) g₀ 1 1 i
        (lieCorrectionZeroCdVField (I := I) (M := M) g₀ g₁ g₀ - lieCorrectionZeroCdVField (I := I) (M := M) g₀ g₁ g_bg)
        (DifferentialGeometry.PDE.RicciFlow.deTurckVectorFieldCovariantDerivativeEndomorphismInsert
          (I := I) (M := M) g₀ g₁ g₀)
      have k2 := lieCorrectionZero_normSq_iteratedCovGrad_sub_le (I := I) (M := M) g₀ 1 1 i
        (lieCorrectionZeroCdVField (I := I) (M := M) g₀ g₁ g₀) (lieCorrectionZeroCdVField (I := I) (M := M) g₀ g₁ g_bg)
      have hc0i : ‖iteratedCovGrad (I := I) g₀ 1 1 i
          (lieCorrectionZeroCdVField (I := I) (M := M) g₀ g₁ g₀)‖ ^ 2 ≤ Fc0 i := by
        refine le_trans ?_ (hc0L2 i hi)
        exact Finset.single_le_sum (f := fun q =>
          ‖iteratedCovGrad (I := I) g₀ 1 1 q (lieCorrectionZeroCdVField (I := I) (M := M) g₀ g₁ g₀)‖ ^ 2)
          (fun q _ => sq_nonneg _) (Finset.mem_range.mpr (by omega))
      have hcbi : ‖iteratedCovGrad (I := I) g₀ 1 1 i
          (lieCorrectionZeroCdVField (I := I) (M := M) g₀ g₁ g_bg)‖ ^ 2 ≤ Fcb i := by
        refine le_trans ?_ (hcbL2 i hi)
        exact Finset.single_le_sum (f := fun q =>
          ‖iteratedCovGrad (I := I) g₀ 1 1 q (lieCorrectionZeroCdVField (I := I) (M := M) g₀ g₁ g_bg)‖ ^ 2)
          (fun q _ => sq_nonneg _) (Finset.mem_range.mpr (by omega))
      linarith [k1, k2, hc0i, hcbi, hWi]
    have hfr_step : fr * ‖iteratedCovGrad (I := I) g₀ 1 1 i
        (slotInsertEndoCc (I := I) (M := M) g₀ 0
          (lieCorrectionZeroNEndoSec (I := I) (M := M) g₀ g₁ g_bg))‖ ^ 2 ≤
        fr * (4 * Fc0 i + 4 * Fcb i + 2 * PW i) :=
      mul_le_mul_of_nonneg_left hzero hfr_nn
    calc ‖iteratedCovGrad (I := I) g₀ 2 2 i
          (lieCorrectionZeroInsertionField (I := I) (M := M) g₀ g₁ g_bg)‖ ^ 2
        ≤ 2 * ‖iteratedCovGrad (I := I) g₀ 2 2 i
            (slotInsertEndoCc (I := I) (M := M) g₀ 1
              (lieCorrectionZeroNEndoSec (I := I) (M := M) g₀ g₁ g_bg))‖ ^ 2 +
          2 * ‖iteratedCovGrad (I := I) g₀ 2 2 i
            (reindexCoefficientInputSlots (I := I) (M := M) g₀ 2 2
              (rsDomDomCongrSection (I := I) (M := M) g₀ 2 2 (Equiv.swap (0 : Fin 2) 1)
                (slotInsertEndoCc (I := I) (M := M) g₀ 1
                  (lieCorrectionZeroNEndoSec (I := I) (M := M) g₀ g₁ g_bg)))
              (Equiv.swap (0 : Fin 2) 1))‖ ^ 2 := hsplitI
      _ = 4 * ‖iteratedCovGrad (I := I) g₀ 2 2 i
            (slotInsertEndoCc (I := I) (M := M) g₀ 1
              (lieCorrectionZeroNEndoSec (I := I) (M := M) g₀ g₁ g_bg))‖ ^ 2 := by
          rw [hswapEq]; ring
      _ ≤ 4 * (fr * ‖iteratedCovGrad (I := I) g₀ 1 1 i
            (slotInsertEndoCc (I := I) (M := M) g₀ 0
              (lieCorrectionZeroNEndoSec (I := I) (M := M) g₀ g₁ g_bg))‖ ^ 2) := by
          have := mul_le_mul_of_nonneg_left hle_endo (by norm_num : (0:ℝ) ≤ 4)
          linarith
      _ ≤ 4 * (fr * (4 * Fc0 i + 4 * Fcb i + 2 * PW i)) := by
          have := mul_le_mul_of_nonneg_left hfr_step (by norm_num : (0:ℝ) ≤ 4)
          linarith
  have hVBi : ‖iteratedCovGrad (I := I) g₀ 2 2 i
      (lieCorrectionZeroVectorBundleField (I := I) (M := M) g₀ g₁)‖ ^ 2 ≤ Fvb i := by
    refine le_trans ?_ (hvbL2 i hi)
    exact Finset.single_le_sum (f := fun q =>
      ‖iteratedCovGrad (I := I) g₀ 2 2 q (lieCorrectionZeroVectorBundleField (I := I) (M := M) g₀ g₁)‖ ^ 2)
      (fun q _ => sq_nonneg _) (Finset.mem_range.mpr (by omega))
  have hAMi : ‖iteratedCovGrad (I := I) g₀ 2 2 i
      (lieCorrectionZeroMixedConnectionField (I := I) (M := M) g₀ g₁ g_bg)‖ ^ 2 ≤ Fam i := by
    refine le_trans ?_ (hamL2 i hi)
    exact Finset.single_le_sum (f := fun q =>
      ‖iteratedCovGrad (I := I) g₀ 2 2 q (lieCorrectionZeroMixedConnectionField (I := I) (M := M) g₀ g₁ g_bg)‖ ^ 2)
      (fun q _ => sq_nonneg _) (Finset.mem_range.mpr (by omega))
  have hRIi : ‖iteratedCovGrad (I := I) g₀ 2 2 i
      (lieCorrectionZeroRiemannField (I := I) (M := M) g₀ g₁)‖ ^ 2 ≤ Fri i := by
    refine le_trans ?_ (hriL2 i hi)
    exact Finset.single_le_sum (f := fun q =>
      ‖iteratedCovGrad (I := I) g₀ 2 2 q (lieCorrectionZeroRiemannField (I := I) (M := M) g₀ g₁)‖ ^ 2)
      (fun q _ => sq_nonneg _) (Finset.mem_range.mpr (by omega))
  refine le_trans hsplit ?_
  have e1 := mul_le_mul_of_nonneg_left hIns (by norm_num : (0:ℝ) ≤ 8)
  have e2 := mul_le_mul_of_nonneg_left hVBi (by norm_num : (0:ℝ) ≤ 8)
  have e3 := mul_le_mul_of_nonneg_left hAMi (by norm_num : (0:ℝ) ≤ 4)
  have e4 := mul_le_mul_of_nonneg_left hRIi (by norm_num : (0:ℝ) ≤ 2)
  linarith

theorem lieCorrectionZeroField_metricPerturbationPath_riemannianFiberNormSq_order0_ballUniform
    (g₀ g_bg : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ Λ : ℝ, 0 ≤ Λ ∧
      ∀ (T T' : SmoothCcTensor g₀ 0 2)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀)
        (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
        {δ' : ℝ} (_hδ'_le : δ' ≤ δ₀)
        (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ'),
        (∀ j : ℕ, j ≤ a + 2 → ‖iteratedCovGrad (I := I) g₀ 0 2 j T‖ ≤ R) →
        (∀ j : ℕ, j ≤ a + 2 → ‖iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ≤ R) →
        ∀ (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 → ∀ x : M,
          riemannianFiberNormSq (I := I) (M := M) g₀ 2 2 x
              ((lieCorrectionZeroField (I := I) (M := M) g₀
                (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg).toSection x) ≤ Λ := by
  classical
  set δ₁ : ℝ := max δ₀ 0 with hδ₁_def
  have hδ₁_nn : 0 ≤ δ₁ := le_max_right _ _
  have hδ₁_lt : δ₁ < 1 := max_lt hδ₀ one_pos
  obtain ⟨Λvb, Fvb, hΛvb_nn, hFvb_nn, hvb⟩ :=
    lieCorrectionZero_vectorBundleField_bounds (I := I) (M := M) g₀ a ha_super hR hδ₁_lt
  obtain ⟨Λam, Fam, hΛam_nn, hFam_nn, ham⟩ :=
    lieCorrectionZero_amixField_bounds (I := I) (M := M) g₀ g_bg a ha_super hR hδ₁_lt
  obtain ⟨Λri, Fri, hΛri_nn, hFri_nn, hri⟩ :=
    lieCorrectionZero_riemannField_bounds (I := I) (M := M) g₀ a ha_super hR hδ₁_lt
  obtain ⟨Λc0, Fc0, hΛc0_nn, hFc0_nn, hc0⟩ :=
    lieCorrectionZero_cdVField_bounds (I := I) (M := M) g₀ g₀ a ha_super hR hδ₁_lt
  obtain ⟨Λcb, Fcb, hΛcb_nn, hFcb_nn, hcb⟩ :=
    lieCorrectionZero_cdVField_bounds (I := I) (M := M) g₀ g_bg a ha_super hR hδ₁_lt
  obtain ⟨ΛW, hΛW_nn, hΛW⟩ :=
    DifferentialGeometry.Analysis.Sobolev.deTurckVectorFieldCovariantDerivativeEndomorphismInsert_metricPerturbationPath_order0_ballUniform
      (I := I) (M := M) g₀ g₀ a ha_super hR hδ₀
  set fr : ℝ := (Module.finrank ℝ E : ℝ) with hfr
  have hfr_nn : 0 ≤ fr := Nat.cast_nonneg _
  refine ⟨8 * (4 * (fr * (4 * Λc0 + 4 * Λcb + 2 * ΛW)))
      + 8 * Λvb + 4 * Λam + 2 * Λri,
    by
      have hin : 0 ≤ fr * (4 * Λc0 + 4 * Λcb + 2 * ΛW) := by positivity
      linarith, ?_⟩
  intro T T' δ hδ_le hδ δ' hδ'_le hδ' hTball hT'ball s hs x
  have hs0 : (0 : ℝ) ≤ s := hs.1
  have hs1 : s ≤ 1 := hs.2
  have h1ms : (0 : ℝ) ≤ 1 - s := by linarith
  set g₁ : SmoothRiemannianMetric I M := metricPerturbationPath (I := I) g₀ T T' hδ hδ' s with hg₁_def
  set Pc : SmoothCcTensor g₀ 0 2 := convexPerturbation (I := I) g₀ T T' s with hPc_def
  have hδ_lt : δ < 1 := lt_of_le_of_lt hδ_le hδ₀
  have hδ'_lt : δ' < 1 := lt_of_le_of_lt hδ'_le hδ₀
  have hδs_raw : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ Pc)
      (|1 - s| * δ' + |s| * δ) := by
    rw [hPc_def]
    exact convexPerturbation_gFibreOpBound_abs (I := I) g₀ T T' hδ hδ' s
  set δP : ℝ := max (|1 - s| * δ' + |s| * δ) 0 with hδP_def
  have hδP_nn : 0 ≤ δP := le_max_right _ _
  have hδP_bound : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ Pc)
    δP :=
    metricCauchySchwarzBound_mono (I := I) (M := M) g₀ _ (le_max_left _ _) hδs_raw
  have hδP_le : δP ≤ δ₁ := by
    refine max_le ?_ hδ₁_nn
    rw [abs_of_nonneg h1ms, abs_of_nonneg hs0]
    have h1 : δ' ≤ δ₁ := le_trans hδ'_le (le_max_left _ _)
    have h2 : δ ≤ δ₁ := le_trans hδ_le (le_max_left _ _)
    nlinarith only [hs0, hs1, h1, h2]
  have htie : ∀ (y : M) (v w : TangentSpace I y),
      g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ Pc y v w := by
    intro y v w
    rw [hg₁_def, hPc_def]
    exact metricPerturbationPath_inner_of_mem (I := I) g₀ T T' hδ hδ'
      (Icc_subset_metricPerturbationPathDomain hδ_lt hδ'_lt hs) y v w
  have hPball : ∀ j : ℕ, j ≤ a + 2 →
      ‖iteratedCovGrad (I := I) g₀ 0 2 j Pc‖ ≤ R := by
    intro j hj
    have heq : iteratedCovGrad (I := I) g₀ 0 2 j Pc
        = (1 - s) • iteratedCovGrad (I := I) g₀ 0 2 j T'
          + s • iteratedCovGrad (I := I) g₀ 0 2 j T := by
      rw [hPc_def]
      rw [show convexPerturbation (I := I) g₀ T T' s = (1 - s) • T' + s • T from rfl,
        iteratedCovGrad_add, iteratedCovGrad_smul, iteratedCovGrad_smul]
    rw [heq]
    calc ‖(1 - s) • iteratedCovGrad (I := I) g₀ 0 2 j T'
            + s • iteratedCovGrad (I := I) g₀ 0 2 j T‖
        ≤ ‖(1 - s) • iteratedCovGrad (I := I) g₀ 0 2 j T'‖
            + ‖s • iteratedCovGrad (I := I) g₀ 0 2 j T‖ := norm_add_le _ _
      _ = (1 - s) * ‖iteratedCovGrad (I := I) g₀ 0 2 j T'‖
            + s * ‖iteratedCovGrad (I := I) g₀ 0 2 j T‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg h1ms, abs_of_nonneg hs0]
      _ ≤ (1 - s) * R + s * R :=
          add_le_add (mul_le_mul_of_nonneg_left (hT'ball j hj) h1ms)
            (mul_le_mul_of_nonneg_left (hTball j hj) hs0)
      _ = R := by ring
  obtain ⟨hvb0, hvbL2⟩ := hvb g₁ Pc htie hδP_le hδP_nn hδP_bound hPball
  obtain ⟨ham0, hamL2⟩ := ham g₁ Pc htie hδP_le hδP_nn hδP_bound hPball
  obtain ⟨hri0, hriL2⟩ := hri g₁ Pc htie hδP_le hδP_nn hδP_bound hPball
  obtain ⟨hc00, hc0L2⟩ := hc0 g₁ Pc htie hδP_le hδP_nn hδP_bound hPball
  obtain ⟨hcb0, hcbL2⟩ := hcb g₁ Pc htie hδP_le hδP_nn hδP_bound hPball
  have hWx : riemannianFiberNormSq (I := I) (M := M) g₀ 1 1 x
      ((DifferentialGeometry.PDE.RicciFlow.deTurckVectorFieldCovariantDerivativeEndomorphismInsert
        (I := I) (M := M) g₀ g₁ g₀).toSection x) ≤ ΛW := by
    rw [hg₁_def]
    exact hΛW T T' hδ_le hδ hδ'_le hδ' hTball hT'ball s hs x
  have hdecomp := lieCorrectionZero_total_decomp (I := I) (M := M) g₀ g₁ g_bg
  have hsplit : riemannianFiberNormSq (I := I) (M := M) g₀ 2 2 x
      ((lieCorrectionZeroField (I := I) (M := M) g₀ g₁ g_bg).toSection x) ≤
      8 * riemannianFiberNormSq (I := I) (M := M) g₀ 2 2 x
        ((lieCorrectionZeroInsertionField (I := I) (M := M) g₀ g₁ g_bg).toSection x) +
      8 * riemannianFiberNormSq (I := I) (M := M) g₀ 2 2 x
        ((lieCorrectionZeroVectorBundleField (I := I) (M := M) g₀ g₁).toSection x) +
      4 * riemannianFiberNormSq (I := I) (M := M) g₀ 2 2 x
        ((lieCorrectionZeroMixedConnectionField (I := I) (M := M) g₀ g₁ g_bg).toSection x) +
      2 * riemannianFiberNormSq (I := I) (M := M) g₀ 2 2 x
        ((lieCorrectionZeroRiemannField (I := I) (M := M) g₀ g₁).toSection x) := by
    rw [hdecomp]
    have k1 := lieFirstOrder_riemannianFiberNormSq_toSection_add_le (I := I) (M := M) g₀ 2 2
      (lieCorrectionZeroInsertionField (I := I) (M := M) g₀ g₁ g_bg + lieCorrectionZeroVectorBundleField (I := I) (M := M) g₀ g₁
        + lieCorrectionZeroMixedConnectionField (I := I) (M := M) g₀ g₁ g_bg)
      (lieCorrectionZeroRiemannField (I := I) (M := M) g₀ g₁) x
    have k2 := lieFirstOrder_riemannianFiberNormSq_toSection_add_le (I := I) (M := M) g₀ 2 2
      (lieCorrectionZeroInsertionField (I := I) (M := M) g₀ g₁ g_bg + lieCorrectionZeroVectorBundleField (I := I) (M := M) g₀ g₁)
      (lieCorrectionZeroMixedConnectionField (I := I) (M := M) g₀ g₁ g_bg) x
    have k3 := lieFirstOrder_riemannianFiberNormSq_toSection_add_le (I := I) (M := M) g₀ 2 2
      (lieCorrectionZeroInsertionField (I := I) (M := M) g₀ g₁ g_bg) (lieCorrectionZeroVectorBundleField (I := I) (M := M) g₀ g₁) x
    linarith [k1, k2, k3]
  have hIns : riemannianFiberNormSq (I := I) (M := M) g₀ 2 2 x
      ((lieCorrectionZeroInsertionField (I := I) (M := M) g₀ g₁ g_bg).toSection x) ≤
      4 * (fr * (4 * Λc0 + 4 * Λcb + 2 * ΛW)) := by
    have hsplitI := lieFirstOrder_riemannianFiberNormSq_toSection_add_le (I := I) (M := M) g₀ 2 2
      (slotInsertEndoCc (I := I) (M := M) g₀ 1 (lieCorrectionZeroNEndoSec (I := I) (M := M) g₀ g₁ g_bg))
      (reindexCoefficientInputSlots (I := I) (M := M) g₀ 2 2
        (rsDomDomCongrSection (I := I) (M := M) g₀ 2 2 (Equiv.swap (0 : Fin 2) 1)
          (slotInsertEndoCc (I := I) (M := M) g₀ 1
            (lieCorrectionZeroNEndoSec (I := I) (M := M) g₀ g₁ g_bg)))
        (Equiv.swap (0 : Fin 2) 1)) x
    have hswapEq : riemannianFiberNormSq (I := I) (M := M) g₀ 2 2 x
        ((reindexCoefficientInputSlots (I := I) (M := M) g₀ 2 2
          (rsDomDomCongrSection (I := I) (M := M) g₀ 2 2 (Equiv.swap (0 : Fin 2) 1)
            (slotInsertEndoCc (I := I) (M := M) g₀ 1
              (lieCorrectionZeroNEndoSec (I := I) (M := M) g₀ g₁ g_bg)))
          (Equiv.swap (0 : Fin 2) 1)).toSection x) =
        riemannianFiberNormSq (I := I) (M := M) g₀ 2 2 x
          ((slotInsertEndoCc (I := I) (M := M) g₀ 1
            (lieCorrectionZeroNEndoSec (I := I) (M := M) g₀ g₁ g_bg)).toSection x) := by
      have h := riemannianFiberNormSq_iteratedCovGrad_rsDomDomCongr_both_eq (I := I) (M := M) g₀ 2 2
        (Equiv.swap (0 : Fin 2) 1) (Equiv.swap (0 : Fin 2) 1)
        (slotInsertEndoCc (I := I) (M := M) g₀ 1
          (lieCorrectionZeroNEndoSec (I := I) (M := M) g₀ g₁ g_bg)) 0 x
      simp only [iteratedCovGrad_zero] at h
      exact h
    have hle_endo : riemannianFiberNormSq (I := I) (M := M) g₀ 2 2 x
        ((slotInsertEndoCc (I := I) (M := M) g₀ 1
          (lieCorrectionZeroNEndoSec (I := I) (M := M) g₀ g₁ g_bg)).toSection x) ≤
        fr * riemannianFiberNormSq (I := I) (M := M) g₀ 1 1 x
          ((slotInsertEndoCc (I := I) (M := M) g₀ 0
            (lieCorrectionZeroNEndoSec (I := I) (M := M) g₀ g₁ g_bg)).toSection x) := by
      have h := riemannianFiberNormSq_iteratedCovGrad_slotInsertEndoCc_le_endo (I := I) (M := M) g₀ 1
        (lieCorrectionZeroNEndoSec (I := I) (M := M) g₀ g₁ g_bg) 0 x
      simp only [iteratedCovGrad_zero] at h
      rw [pow_one] at h
      exact h
    have hzero : riemannianFiberNormSq (I := I) (M := M) g₀ 1 1 x
        ((slotInsertEndoCc (I := I) (M := M) g₀ 0
          (lieCorrectionZeroNEndoSec (I := I) (M := M) g₀ g₁ g_bg)).toSection x) ≤
        4 * Λc0 + 4 * Λcb + 2 * ΛW := by
      rw [lieCorrectionZero_NEndoIns_decomp (I := I) (M := M) g₀ g₁ g_bg]
      have k1 := lieCorrectionZero_riemannianFiberNormSq_toSection_sub_le (I := I) (M := M) g₀ 1 1
        (lieCorrectionZeroCdVField (I := I) (M := M) g₀ g₁ g₀ - lieCorrectionZeroCdVField (I := I) (M := M) g₀ g₁ g_bg)
        (DifferentialGeometry.PDE.RicciFlow.deTurckVectorFieldCovariantDerivativeEndomorphismInsert
          (I := I) (M := M) g₀ g₁ g₀) x
      have k2 := lieCorrectionZero_riemannianFiberNormSq_toSection_sub_le (I := I) (M := M) g₀ 1 1
        (lieCorrectionZeroCdVField (I := I) (M := M) g₀ g₁ g₀) (lieCorrectionZeroCdVField (I := I) (M := M) g₀ g₁ g_bg) x
      linarith [k1, k2, hc00 x, hcb0 x, hWx]
    calc riemannianFiberNormSq (I := I) (M := M) g₀ 2 2 x
          ((lieCorrectionZeroInsertionField (I := I) (M := M) g₀ g₁ g_bg).toSection x)
        ≤ 2 * riemannianFiberNormSq (I := I) (M := M) g₀ 2 2 x
            ((slotInsertEndoCc (I := I) (M := M) g₀ 1
              (lieCorrectionZeroNEndoSec (I := I) (M := M) g₀ g₁ g_bg)).toSection x) +
          2 * riemannianFiberNormSq (I := I) (M := M) g₀ 2 2 x
            ((reindexCoefficientInputSlots (I := I) (M := M) g₀ 2 2
              (rsDomDomCongrSection (I := I) (M := M) g₀ 2 2 (Equiv.swap (0 : Fin 2) 1)
                (slotInsertEndoCc (I := I) (M := M) g₀ 1
                  (lieCorrectionZeroNEndoSec (I := I) (M := M) g₀ g₁ g_bg)))
              (Equiv.swap (0 : Fin 2) 1)).toSection x) := hsplitI
      _ = 4 * riemannianFiberNormSq (I := I) (M := M) g₀ 2 2 x
            ((slotInsertEndoCc (I := I) (M := M) g₀ 1
              (lieCorrectionZeroNEndoSec (I := I) (M := M) g₀ g₁ g_bg)).toSection x) := by
          rw [hswapEq]; ring
      _ ≤ 4 * (fr * riemannianFiberNormSq (I := I) (M := M) g₀ 1 1 x
            ((slotInsertEndoCc (I := I) (M := M) g₀ 0
              (lieCorrectionZeroNEndoSec (I := I) (M := M) g₀ g₁ g_bg)).toSection x)) := by
          have := mul_le_mul_of_nonneg_left hle_endo (by norm_num : (0:ℝ) ≤ 4)
          linarith
      _ ≤ 4 * (fr * (4 * Λc0 + 4 * Λcb + 2 * ΛW)) := by
          have hstep := mul_le_mul_of_nonneg_left hzero hfr_nn
          have := mul_le_mul_of_nonneg_left hstep (by norm_num : (0:ℝ) ≤ 4)
          linarith
  refine le_trans hsplit ?_
  have e1 := mul_le_mul_of_nonneg_left hIns (by norm_num : (0:ℝ) ≤ 8)
  have e2 := mul_le_mul_of_nonneg_left (hvb0 x) (by norm_num : (0:ℝ) ≤ 8)
  have e3 := mul_le_mul_of_nonneg_left (ham0 x) (by norm_num : (0:ℝ) ≤ 4)
  have e4 := mul_le_mul_of_nonneg_left (hri0 x) (by norm_num : (0:ℝ) ≤ 2)
  linarith

end DifferentialGeometry.Analysis.Spectral
