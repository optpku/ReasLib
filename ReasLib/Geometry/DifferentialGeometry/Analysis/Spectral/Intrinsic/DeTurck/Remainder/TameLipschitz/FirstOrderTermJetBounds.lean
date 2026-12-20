/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.MetricPrincipalDefect.Deviation
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.TensorHilbert.DeTurckLie.FirstOrderTerm.BackgroundCoefficientBounds
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.TensorHilbert.DeTurckLie.FirstOrderTerm.ConnectionDifferenceBounds
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.TensorHilbert.OperatorField.TameProduct
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.Remainder.Defs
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
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.ConnectionDifference.InverseMetricDifferenceCoefficient
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.CurvatureCoefficientField
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.Linearization
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.RHS.Realization.Section
import ReasLib.Geometry.DifferentialGeometry.Analysis.Parabolic.RicciLinearization.CovariantJetDecomposition.OperatorField.Application
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Parametric.PathIntegralFibreNorm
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
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.Remainder.TameLipschitz.ConnectionLaplacianJetBounds
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.Remainder.TameLipschitz.RicciCoefficientBounds
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.LieCorrection.TameBounds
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

open DifferentialGeometry.TensorMetric (riemannianFiberNormSq)

open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Analysis.Sobolev
    DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Integral.L2

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral (traceHessianCoeff domDomCongrSection)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance instCompleteSpaceE_tame : CompleteSpace E :=
  FiniteDimensional.complete ℝ E



theorem pAO_traceHessian_jetSum_tame (g₀ : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ Q : ℕ → ℝ, (∀ i, 0 ≤ Q i) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hδP : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P) δ),
        (∀ j : ℕ, j ≤ a + 2 → ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ≤ R) →
        ∀ i : ℕ,
          ∑ n ∈ Finset.range (i + 1),
            ‖iteratedCovGrad (I := I) g₀ 4 2 n
              (traceHessianCoeff (I := I) (M := M) g₀ g₁)‖ ^ 2 ≤
            Q i * (1 + ∑ q ∈ Finset.range (i + 1),
              ‖iteratedCovGrad (I := I) g₀ 0 2 q P‖ ^ 2) := by
  obtain ⟨K, hK, h⟩ := metricCoefficient_perOrder_l2_tame g₀ (traceHessianCoeff g₀)
    (by positivity) (traceHessianCoeff_sub_riemannianFiberNormSq_le g₀) a ha_super hR hδ₀
  refine ⟨fun i => ∑ j ∈ Finset.range (i + 1), K j,
    fun i => Finset.sum_nonneg (fun j _ => hK j), ?_⟩
  intro g₁ P htie δ hδ_le _ hδP hPball i
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j hj => (h g₁ P hδ_le hδP htie hPball j).trans ?_
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (Finset.single_le_sum
    (f := fun q => ‖iteratedCovGrad g₀ 0 2 q P‖ ^ 2) (fun _ _ => sq_nonneg _) hj)) (hK j)

theorem pAO_connectionDifferenceSection_jetL2_tame (g₀ : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ F : ℕ → ℝ, (∀ l, 0 ≤ F l) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hδP : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P) δ),
        (∀ j : ℕ, j ≤ a + 2 → ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ≤ R) →
        ∀ l : ℕ,
          ‖iteratedCovGrad (I := I) g₀ 1 2 l (connectionDifferenceSection (I := I) g₁ g₀)‖ ^ 2 ≤
            F l * (1 + ∑ q ∈ Finset.range (l + 2),
              ‖iteratedCovGrad (I := I) g₀ 0 2 q P‖ ^ 2) := by
  classical
  obtain ⟨CA, hCA_nn, hCA⟩ :=
    exists_riemannianFiberNormSq_iteratedCovGrad_connectionDifferenceSection_tgrid (I := I) (M := M) g₀ hδ₀
  obtain ⟨Kt, hKt_nn, hKt⟩ :=
    antidiagonalTupleGrid_integral_ballUniform_tameWindow (I := I) (M := M) g₀ a ha_super hR
  refine ⟨fun l => CA l * ∑ k ∈ Finset.range (l + 2), Kt k,
    fun l => mul_nonneg (hCA_nn l)
      (Finset.sum_nonneg fun k _ => hKt_nn k), ?_⟩
  intro g₁ P htie δ hδ_le hδ0 hδP hPball l
  set W : ℝ := 1 + ∑ q ∈ Finset.range (l + 2),
    ‖iteratedCovGrad (I := I) g₀ 0 2 q P‖ ^ 2 with hW_def
  have hW1 : (1 : ℝ) ≤ W := by
    rw [hW_def]
    have : (0 : ℝ) ≤ ∑ q ∈ Finset.range (l + 2),
        ‖iteratedCovGrad (I := I) g₀ 0 2 q P‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith
  have hint_all : ∀ k ∈ Finset.range (l + 2), MeasureTheory.Integrable
      (fun x => ∑ n ∈ Finset.range (k + 1),
        ∑ e ∈ Finset.Nat.antidiagonalTuple n k,
          ∏ m : Fin n,
            riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
              ((iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x))
      (riemannianVolumeMeasure (I := I) (M := M) g₀) :=
    fun k _ => (hKt P hPball k).1
  have hptw : ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + l) x
        ((iteratedCovGrad (I := I) g₀ 1 2 l
          (connectionDifferenceSection (I := I) g₁ g₀)).toSection x) ≤
      CA l * ∑ k ∈ Finset.range (l + 2),
        Combinatorics.antidiagonalTupleGrid
          (fun j' => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + j') x
            ((iteratedCovGrad (I := I) g₀ 0 2 j' P).toSection x)) k :=
    fun x => hCA g₁ P htie hδ_le hδ0 hδP l x
  have hgrid_eq : ∀ (x : M) (k : ℕ),
      Combinatorics.antidiagonalTupleGrid
        (fun j' => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + j') x
          ((iteratedCovGrad (I := I) g₀ 0 2 j' P).toSection x)) k =
      ∑ n ∈ Finset.range (k + 1),
        ∑ e ∈ Finset.Nat.antidiagonalTuple n k,
          ∏ m : Fin n,
            riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
              ((iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x) :=
    fun x k => rfl
  have hint : MeasureTheory.Integrable
      (fun x => CA l * ∑ k ∈ Finset.range (l + 2),
        Combinatorics.antidiagonalTupleGrid
          (fun j' => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + j') x
            ((iteratedCovGrad (I := I) g₀ 0 2 j' P).toSection x)) k)
      (riemannianVolumeMeasure (I := I) (M := M) g₀) := by
    refine MeasureTheory.Integrable.const_mul ?_ (CA l)
    have : (fun x => ∑ k ∈ Finset.range (l + 2),
        Combinatorics.antidiagonalTupleGrid
          (fun j' => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + j') x
            ((iteratedCovGrad (I := I) g₀ 0 2 j' P).toSection x)) k) =
        (fun x => ∑ k ∈ Finset.range (l + 2),
          ∑ n ∈ Finset.range (k + 1),
            ∑ e ∈ Finset.Nat.antidiagonalTuple n k,
              ∏ m : Fin n,
                riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
                  ((iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x)) := by
      funext x
      exact Finset.sum_congr rfl (fun k _ => hgrid_eq x k)
    rw [this]
    exact MeasureTheory.integrable_finsetSum (Finset.range (l + 2)) hint_all
  have key := normSq_le_integral_of_pointwise_fiberNormSq_le_rs (I := I) (M := M) g₀ 1 (2 + l)
    (iteratedCovGrad (I := I) g₀ 1 2 l (connectionDifferenceSection (I := I) g₁ g₀))
    (fun x => CA l * ∑ k ∈ Finset.range (l + 2),
      Combinatorics.antidiagonalTupleGrid
        (fun j' => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + j') x
          ((iteratedCovGrad (I := I) g₀ 0 2 j' P).toSection x)) k)
    hint hptw
  refine le_trans key ?_
  rw [MeasureTheory.integral_const_mul]
  have hsum_int_eq : (∫ x, ∑ k ∈ Finset.range (l + 2),
      Combinatorics.antidiagonalTupleGrid
        (fun j' => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + j') x
          ((iteratedCovGrad (I := I) g₀ 0 2 j' P).toSection x)) k
      ∂(riemannianVolumeMeasure (I := I) (M := M) g₀)) =
      ∑ k ∈ Finset.range (l + 2), ∫ x,
        ∑ n ∈ Finset.range (k + 1),
          ∑ e ∈ Finset.Nat.antidiagonalTuple n k,
            ∏ m : Fin n,
              riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
                ((iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x)
        ∂(riemannianVolumeMeasure (I := I) (M := M) g₀) := by
    rw [show (fun x => ∑ k ∈ Finset.range (l + 2),
        Combinatorics.antidiagonalTupleGrid
          (fun j' => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + j') x
            ((iteratedCovGrad (I := I) g₀ 0 2 j' P).toSection x)) k) =
        (fun x => ∑ k ∈ Finset.range (l + 2),
          ∑ n ∈ Finset.range (k + 1),
            ∑ e ∈ Finset.Nat.antidiagonalTuple n k,
              ∏ m : Fin n,
                riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
                  ((iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x)) from by
      funext x
      exact Finset.sum_congr rfl (fun k _ => hgrid_eq x k)]
    exact MeasureTheory.integral_finsetSum (Finset.range (l + 2)) hint_all
  rw [hsum_int_eq, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (hCA_nn l)
  rw [Finset.sum_mul]
  refine le_trans (Finset.sum_le_sum (fun k hk => (hKt P hPball k).2)) ?_
  refine Finset.sum_le_sum (fun k hk => ?_)
  refine mul_le_mul_of_nonneg_left ?_ (hKt_nn k)
  have hk2 : k + 1 ≤ l + 2 := by
    have := Finset.mem_range.mp hk; omega
  rw [hW_def]
  have hmono : ∑ q ∈ Finset.range (k + 1), ‖iteratedCovGrad (I := I) g₀ 0 2 q P‖ ^ 2 ≤
      ∑ q ∈ Finset.range (l + 2), ‖iteratedCovGrad (I := I) g₀ 0 2 q P‖ ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono hk2) (fun _ _ _ => sq_nonneg _)
  linarith

open DifferentialGeometry.Analysis.Parabolic.TensorSpectral (sharpFlatEndoCc) in
theorem pAO_sharpFlat_jetSum_tame (g₀ : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ F : ℕ → ℝ, (∀ l, 0 ≤ F l) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hδP : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P) δ),
        (∀ j : ℕ, j ≤ a + 2 → ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ≤ R) →
        ∀ l : ℕ,
          ∑ q ∈ Finset.range (l + 1),
            ‖iteratedCovGrad (I := I) g₀ 1 1 q (sharpFlatEndoCc (I := I) g₀ g₁)‖ ^ 2 ≤
            F l * (1 + ∑ q ∈ Finset.range (l + 2),
              ‖iteratedCovGrad (I := I) g₀ 0 2 q P‖ ^ 2) := by
  classical
  obtain ⟨Cb, hCb_nn, hCb⟩ :=
    exists_metricComparisonDifferenceEndomorphismField_covariant_jet_bound
      (I := I) (M := M) g₀ hδ₀
  obtain ⟨Kt, hKt_nn, hKt⟩ :=
    antidiagonalTupleGrid_integral_ballUniform_tameWindow (I := I) (M := M) g₀ a ha_super hR
  set IdIns : SmoothCcTensor g₀ 1 1 :=
    slotInsertEndoCc (I := I) (M := M) g₀ 0
      (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₀) with hIdIns_def
  refine ⟨fun l => ∑ q ∈ Finset.range (l + 1),
      (2 * (Cb q * Kt q) + 2 * ‖iteratedCovGrad (I := I) g₀ 1 1 q IdIns‖ ^ 2),
    fun l => Finset.sum_nonneg fun q _ => add_nonneg
      (mul_nonneg (by norm_num) (mul_nonneg (hCb_nn q) (hKt_nn q)))
      (mul_nonneg (by norm_num) (sq_nonneg _)), ?_⟩
  intro g₁ P htie δ hδ_le hδ0 hδP hPball l
  set W : ℝ := 1 + ∑ q ∈ Finset.range (l + 2),
    ‖iteratedCovGrad (I := I) g₀ 0 2 q P‖ ^ 2 with hW_def
  have hW1 : (1 : ℝ) ≤ W := by
    rw [hW_def]
    have : (0 : ℝ) ≤ ∑ q ∈ Finset.range (l + 2),
        ‖iteratedCovGrad (I := I) g₀ 0 2 q P‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith
  set DiffIns : SmoothCcTensor g₀ 1 1 :=
    slotInsertEndoCc (I := I) (M := M) g₀ 0 (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁)
    with hDiffIns_def
  have hdecomp : sharpFlatEndoCc (I := I) g₀ g₁ = DiffIns + IdIns := by
    exact DifferentialGeometry.Analysis.Sobolev.sharpFlatEndoCc_eq_sum_slotInsert g₀ g₁
  have hterm : ∀ q ∈ Finset.range (l + 1),
      ‖iteratedCovGrad (I := I) g₀ 1 1 q (sharpFlatEndoCc (I := I) g₀ g₁)‖ ^ 2 ≤
        (2 * (Cb q * Kt q) + 2 * ‖iteratedCovGrad (I := I) g₀ 1 1 q IdIns‖ ^ 2) * W := by
    intro q hq
    have hq_le : q + 1 ≤ l + 2 := by have := Finset.mem_range.mp hq; omega
    obtain ⟨hgi, hgb⟩ := hKt P hPball q
    have hDq : ‖iteratedCovGrad (I := I) g₀ 1 1 q DiffIns‖ ^ 2 ≤ Cb q * Kt q * W := by
      have hint : MeasureTheory.Integrable
          (fun x => Cb q *
            (∑ n ∈ Finset.range (q + 1), ∑ e ∈ Finset.Nat.antidiagonalTuple n q,
              ∏ m : Fin n, riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
                ((iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x)))
          (riemannianVolumeMeasure (I := I) (M := M) g₀) := hgi.const_mul _
      have hkey := normSq_le_integral_of_pointwise_fiberNormSq_le_rs (I := I) (M := M) g₀
        1 (1 + q) (iteratedCovGrad (I := I) g₀ 1 1 q DiffIns) _ hint
        (fun x => hCb g₁ P htie hδ_le hδ0 hδP q x)
      refine le_trans hkey ?_
      rw [MeasureTheory.integral_const_mul]
      have hwin : Kt q * (1 + ∑ j ∈ Finset.range (q + 1),
          ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) ≤ Kt q * W := by
        refine mul_le_mul_of_nonneg_left ?_ (hKt_nn q)
        rw [hW_def]
        have hmono : ∑ j ∈ Finset.range (q + 1),
            ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2 ≤
            ∑ j ∈ Finset.range (l + 2), ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hq_le)
            (fun _ _ _ => sq_nonneg _)
        linarith
      refine le_trans (mul_le_mul_of_nonneg_left hgb (hCb_nn q)) ?_
      refine le_trans (mul_le_mul_of_nonneg_left hwin (hCb_nn q)) (le_of_eq (by ring))
    have hsplit : ‖iteratedCovGrad (I := I) g₀ 1 1 q (sharpFlatEndoCc (I := I) g₀ g₁)‖ ^ 2 ≤
        2 * ‖iteratedCovGrad (I := I) g₀ 1 1 q DiffIns‖ ^ 2 +
          2 * ‖iteratedCovGrad (I := I) g₀ 1 1 q IdIns‖ ^ 2 := by
      rw [hdecomp]
      exact lieFirstOrder_normSq_iteratedCovGrad_add_le (I := I) (M := M) g₀ 1 1 q DiffIns IdIns
    have hexp : (2 * (Cb q * Kt q) + 2 * ‖iteratedCovGrad (I := I) g₀ 1 1 q IdIns‖ ^ 2) * W =
        2 * (Cb q * Kt q * W) + 2 * ‖iteratedCovGrad (I := I) g₀ 1 1 q IdIns‖ ^ 2 * W := by
      ring
    have hIdW : ‖iteratedCovGrad (I := I) g₀ 1 1 q IdIns‖ ^ 2 ≤
        ‖iteratedCovGrad (I := I) g₀ 1 1 q IdIns‖ ^ 2 * W :=
      le_mul_of_one_le_right (sq_nonneg _) hW1
    linarith [hsplit, hDq, hIdW, hexp]
  refine le_trans (Finset.sum_le_sum hterm) ?_
  rw [← Finset.sum_mul]

theorem pAO_deTurckLieFirstOrderBackgroundCoefficient_jetL2_tame (g₀ g_bg : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ F : ℕ → ℝ, (∀ l, 0 ≤ F l) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hδP : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P) δ),
        (∀ j : ℕ, j ≤ a + 2 → ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ≤ R) →
        ∀ l : ℕ,
          ‖iteratedCovGrad (I := I) g₀ 1 2 l
              (deTurckLieFirstOrderBackgroundCoefficient (I := I) (M := M) g₀ g₁ g_bg)‖ ^ 2 ≤
            F l * (1 + ∑ q ∈ Finset.range (l + 2),
              ‖iteratedCovGrad (I := I) g₀ 0 2 q P‖ ^ 2) := by
  classical
  obtain ⟨Λκ, Fκtr, hΛκ_nn, hFκtr_nn, hκ⟩ :=
    metricConnectionDifferenceLoweredCoefficient_jetL2_ballUniform g₀ g_bg a (by omega) R δ₀
  obtain ⟨Λsf, Fsftr, hΛsf_nn, hFsftr_nn, hsf⟩ :=
    _root_.DifferentialGeometry.Analysis.Sobolev.lieFirstOrder_sharpFlat_bounds (I := I) (M := M) g₀ a ha_super hR hδ₀
  obtain ⟨Fκt, hFκt_nn, hκt⟩ :=
    metricConnectionDifferenceLoweredCoefficient_jetL2_tame g₀ g_bg δ₀
  obtain ⟨Fsft, hFsft_nn, hsft⟩ :=
    pAO_sharpFlat_jetSum_tame (I := I) (M := M) g₀ a ha_super hR hδ₀
  obtain ⟨C2b, hC2b_nn, hC2b⟩ := exists_operatorFieldComposition_l2_tame g₀ 1 1 2
  refine ⟨fun l => diagonalGridGrowthFactor (E := E) l * (C2b l * (Λsf * Fκt l + Λκ * Fsft l)),
    fun l => mul_nonneg (diagonalGridGrowthFactor_nonneg (E := E) l)
      (mul_nonneg (hC2b_nn l) (add_nonneg (mul_nonneg hΛsf_nn (hFκt_nn l))
        (mul_nonneg hΛκ_nn (hFsft_nn l)))), ?_⟩
  intro g₁ P htie δ hδ_le hδ0 hδP hPball l
  obtain ⟨hκ0, _⟩ := hκ g₁ P htie hδ_le hδ0 hδP hPball
  obtain ⟨hsf0, _⟩ := hsf g₁ P htie hδ_le hδ0 hδP hPball
  have hκtW := hκt g₁ P htie hδ_le hδ0 hδP l
  have hsftW := hsft g₁ P htie hδ_le hδ0 hδP hPball l
  have hdef : deTurckLieFirstOrderBackgroundCoefficient (I := I) (M := M) g₀ g₁ g_bg =
      ccOperatorFieldComp (I := I) (M := M) g₀ 1 1 2
        (DifferentialGeometry.Analysis.Parabolic.TensorSpectral.cometricRaiseSlot0Field (I := I)
          (M := M) g₀ 1
          (domDomCongrSection (I := I) g₀ lieFirstOrderRhoSlot0
            (deTurckLieFirstOrderBackgroundLoweredConnectionDifference (I := I) (M := M) g₀ g₁ g_bg)))
        (DifferentialGeometry.Analysis.Parabolic.TensorSpectral.sharpFlatEndoCc (I := I) g₀ g₁) :=
          rfl
  have hA0 : ∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ 1 2 x
      ((DifferentialGeometry.Analysis.Parabolic.TensorSpectral.cometricRaiseSlot0Field (I := I)
        (M := M) g₀ 1
        (domDomCongrSection (I := I) g₀ lieFirstOrderRhoSlot0
          (deTurckLieFirstOrderBackgroundLoweredConnectionDifference (I := I) (M := M) g₀ g₁ g_bg))).toSection x) ≤ Λκ := by
    intro x
    have h := riemannianFiberNormSq_iteratedCovGrad_cometricRaise_domDomCongrSection (I := I) (M := M) g₀ lieFirstOrderRhoSlot0
      (deTurckLieFirstOrderBackgroundLoweredConnectionDifference (I := I) (M := M) g₀ g₁ g_bg) 0 x
    simp only [iteratedCovGrad_zero] at h
    calc riemannianFiberNormSq (I := I) (M := M) g₀ 1 2 x
          ((DifferentialGeometry.Analysis.Parabolic.TensorSpectral.cometricRaiseSlot0Field (I := I)
            (M := M) g₀ 1
            (domDomCongrSection (I := I) g₀ lieFirstOrderRhoSlot0
              (deTurckLieFirstOrderBackgroundLoweredConnectionDifference (I := I) (M := M) g₀ g₁ g_bg))).toSection x)
        = riemannianFiberNormSq (I := I) (M := M) g₀ 0 3 x
            ((deTurckLieFirstOrderBackgroundLoweredConnectionDifference (I := I) (M := M) g₀ g₁ g_bg).toSection x) := h
      _ = riemannianFiberNormSq (I := I) (M := M) g₀ 0 3 x
            ((metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g₀ g₁ g_bg).toSection x) :=
          riemannianFiberNormSq_deTurckLieFirstOrderBackgroundLoweredConnectionDifference (I := I) (M := M) g₀ g₁ g_bg x
      _ ≤ Λκ := hκ0 x
  have hAL2 : ∑ n ∈ Finset.range (l + 1),
      ‖iteratedCovGrad (I := I) g₀ 1 2 n
        (DifferentialGeometry.Analysis.Parabolic.TensorSpectral.cometricRaiseSlot0Field (I := I)
          (M := M) g₀ 1
          (domDomCongrSection (I := I) g₀ lieFirstOrderRhoSlot0
            (deTurckLieFirstOrderBackgroundLoweredConnectionDifference (I := I) (M := M) g₀ g₁ g_bg)))‖ ^ 2 ≤
      Fκt l * (1 + ∑ q ∈ Finset.range (l + 2),
        ‖iteratedCovGrad (I := I) g₀ 0 2 q P‖ ^ 2) := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun n _ => ?_)) hκtW
    rw [normSq_iteratedCovGrad_cometricRaise_domDomCongrSection (I := I) (M := M) g₀ lieFirstOrderRhoSlot0
        (deTurckLieFirstOrderBackgroundLoweredConnectionDifference (I := I) (M := M) g₀ g₁ g_bg) n,
      normSq_iteratedCovGrad_deTurckLieFirstOrderBackgroundLoweredConnectionDifference (I := I) (M := M) g₀ g₁ g_bg n]
  rw [hdef]
  refine le_trans (hC2b
    (DifferentialGeometry.Analysis.Parabolic.TensorSpectral.cometricRaiseSlot0Field (I := I)
      (M := M) g₀ 1
      (domDomCongrSection (I := I) g₀ lieFirstOrderRhoSlot0
        (deTurckLieFirstOrderBackgroundLoweredConnectionDifference (I := I) (M := M) g₀ g₁ g_bg)))
    (DifferentialGeometry.Analysis.Parabolic.TensorSpectral.sharpFlatEndoCc (I := I) g₀ g₁) l
    Λκ Λsf
    (Fκt l * (1 + ∑ q ∈ Finset.range (l + 2),
      ‖iteratedCovGrad (I := I) g₀ 0 2 q P‖ ^ 2))
    (Fsft l * (1 + ∑ q ∈ Finset.range (l + 2),
      ‖iteratedCovGrad (I := I) g₀ 0 2 q P‖ ^ 2))
    hΛκ_nn hΛsf_nn hA0 hsf0 hAL2 hsftW) (le_of_eq (by ring))

end DifferentialGeometry.Analysis.Spectral

end
