/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.Tensor.Chart.Components
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.ChartTensor.ChartGeometry.GoodSetMeasure
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.Estimates.ChristoffelCorrection.ChristoffelL2BoundFromH1
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.Estimates.ChartComponent.ComponentL2BoundUniform
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.Estimates.ChristoffelCorrection.CovL2BoundFromH1
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.Variational.H1Compl
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.Variational.PreHilbert
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.UniformChartBounds.Tensor.SlotChartSmoothness
import ReasLib.Geometry.DifferentialGeometry.Geometry.Connection.ChartTensorNabla.TensorRS.ChartTensorRSCovariantDerivativeAgreement
import ReasLib.Geometry.DifferentialGeometry.Analysis.Elliptic.TensorRegularity.CovariantDerivativeBounds.SlotCorrection.Kernel
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.UniformChartBounds.Tensor.FiberFromModel
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.UniformChartBounds.Tensor.FiberToModel
import ReasLib.Geometry.DifferentialGeometry.Analysis.Integration.LpNorm
import Mathlib.MeasureTheory.Integral.IntegrableOn
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.NormEstimates.TensorComponent.GradientL2Atoms.CovariantChartSource
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.NormEstimates.TensorComponent.GradientL2Atoms.Measurability
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.NormEstimates.TensorComponent.GradientL2Atoms.CovariantRiemannian
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.NormEstimates.TensorComponent.GradientL2Atoms.ChristoffelSlotFiberNormBound
open DifferentialGeometry.TensorMetric
  (tensorInnerPointwise
    tensorInnerPointwise_nonneg)
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection


noncomputable section


open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal NNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace TensorSpectral

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.DivergenceTheorem


section RawAtoms

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
omit [CompactSpace M] in
private lemma scalarOnE_raw_eq_raw_on_pouTsupport
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (S : SmoothCcTensor g r s)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    {b : M} (hb : b ∈ tsupport (fun x : M =>
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x)) :
    scalarOnE (I := I) α
        (tensorChartComponentRaw (I := I) (M := M) g r s S α Idx Jdx)
        (extChartAt I α b) =
      tensorChartComponentRaw (I := I) (M := M) g r s S α Idx Jdx b := by
  apply scalarOnE_extChartAt
  rw [extChartAt_source_eq_chartAt_source (I := I)]
  exact pouTsupport_subset_baseSet (I := I) α hb

lemma le_sqrt_of_sq_le {x y : ℝ≥0∞} (h : x ^ 2 ≤ y) :
    x ≤ y ^ ((1 : ℝ) / 2) := by
  have h_xpow : x = (x ^ 2) ^ ((1 : ℝ) / 2) := by
    rw [← ENNReal.rpow_natCast x 2, ← ENNReal.rpow_mul]
    norm_num
  conv_lhs => rw [h_xpow]
  exact ENNReal.rpow_le_rpow h (by norm_num)

lemma sqrt_ofReal_eq_ofReal_sqrt {S : ℝ} (hS : 0 ≤ S) :
    (ENNReal.ofReal S) ^ ((1 : ℝ) / 2) = ENNReal.ofReal (Real.sqrt S) := by
  rw [show S = Real.sqrt S * Real.sqrt S from (Real.mul_self_sqrt hS).symm,
    ENNReal.ofReal_mul (Real.sqrt_nonneg _),
    show (ENNReal.ofReal (Real.sqrt S)) * (ENNReal.ofReal (Real.sqrt S)) =
      (ENNReal.ofReal (Real.sqrt S)) ^ 2 from by ring,
    ← ENNReal.rpow_natCast _ 2, ← ENNReal.rpow_mul]
  norm_num

lemma eLpNorm_two_le_ofReal_sqrt
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    {S : ℝ} (hS : 0 ≤ S)
    (h_sq : (eLpNorm f 2 μ) ^ 2 ≤ ENNReal.ofReal S) :
    eLpNorm f 2 μ ≤ ENNReal.ofReal (Real.sqrt S) := by
  exact ENNReal.le_ofReal_sqrt_of_sq_le hS h_sq

omit [NeZero (Module.finrank ℝ E)] in
theorem exists_integral_indicator_tsupp_raw_sq_le_const_mul_h1NormSq
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (S : SmoothCcTensorH1 g r s)
        (Idx : Fin r → Fin (Module.finrank ℝ E))
        (Jdx : Fin s → Fin (Module.finrank ℝ E)),
        eLpNorm
          (fun b : M => (tsupport (fun x : M =>
              ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x)).indicator
            (fun b' : M =>
              scalarOnE (I := I) α
                (tensorChartComponentRaw (I := I) (M := M)
                  g r s S.toCcTensor α Idx Jdx)
                (extChartAt I α b')) b) 2
            (riemannianVolumeMeasure (I := I) (M := M) g) ≤
          ENNReal.ofReal C * (‖S‖₊ : ℝ≥0∞) := by
  obtain ⟨C, hC, h⟩ := eLpNorm_indicator_raw_le_uniform_on_compact g r s α
    (pouTsupport_isCompact (I := I) α) (pouTsupport_subset_baseSet (I := I) α)
  refine ⟨C, hC, fun S Idx Jdx => ?_⟩
  refine le_trans ?_ ((h S.toCcTensor Idx Jdx).trans (mul_le_mul' le_rfl S.ofReal_tensorL2Norm_le))
  apply le_of_eq
  apply eLpNorm_congr_ae
  refine .of_forall fun b => ?_
  dsimp only
  by_cases hb : b ∈ tsupport (fun x : M => (chartAtlasPOU I M α) x)
  · rw [Set.indicator_of_mem hb, Set.indicator_of_mem hb]
    exact scalarOnE_raw_eq_raw_on_pouTsupport g r s α S.toCcTensor Idx Jdx hb
  · rw [Set.indicator_of_notMem hb, Set.indicator_of_notMem hb]


end RawAtoms

section ChristoffelAtomsRiemannian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Module.Finite ℝ E]
  [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private local instance tensorRSRiemannianNormedAddCommGroup
    (r s : ℕ)
    [h : Bundle.RiemannianBundle (fun b : M => TensorRSSpace r s I b)] (b : M) :
    NormedAddCommGroup (TensorRSSpace r s I b) :=
  (h.g.toCore b).toNormedAddCommGroupOfTopology
    (h.g.continuousAt b) (h.g.isVonNBounded b)

open DifferentialGeometry.Tensor.Tensor0SRiemannian

attribute [-instance] Bundle.continuousMultilinearMap.instNormedAddCommGroup
  Bundle.continuousMultilinearMap.instNormedSpace
  Tensor0SBundle.tensorRSSpaceNormedAddCommGroup
  Tensor0SBundle.tensorRSSpaceNormedSpace in
omit [CompleteSpace E] in
theorem exists_eLpNorm_sq_pou_mul_sqrt_sum_christoffel_correction_le_const_mul_h1NormSq
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (j : Fin (Module.finrank ℝ E)) :
    letI : Bundle.RiemannianBundle (fun b : M => TensorRSSpace r s I b) :=
      Tensor0SBundle.tensorRSRiemannianBundle (I := I) (M := M) g r s
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (S : SmoothCcTensorH1 g r s),
        eLpNorm
            (fun b : M =>
              ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) b *
                Real.sqrt
                  ((∑ k : Fin r,
                      ‖chartTensorRSInputSlotCorrection (I := I) r s g α
                          (fun b' => S.toCcTensor.toSection b')
                          (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j) b k‖ ^ 2) +
                    (∑ l : Fin s,
                      ‖chartTensorRSOutputSlotCorrection (I := I) r s g α
                          (fun b' => S.toCcTensor.toSection b')
                          (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j) b l‖ ^ 2)))
            2 (riemannianVolumeMeasure (I := I) (M := M) g) ≤
          ENNReal.ofReal C * (‖S‖₊ : ℝ≥0∞) := by
  classical
  let : Bundle.RiemannianBundle (fun b : M => TensorRSSpace r s I b) :=
    Tensor0SBundle.tensorRSRiemannianBundle (I := I) (M := M) g r s
  obtain ⟨M_F_in, hM_F_in_nn, hM_F_in_le⟩ :=
    chartTensorRSInputSlotCorrection_riemannian_norm_le_on_pouTsupport_local
      (I := I) (M := M) g r s α
  obtain ⟨M_F_out, hM_F_out_nn, hM_F_out_le⟩ :=
    chartTensorRSOutputSlotCorrection_riemannian_norm_le_on_pouTsupport_local
      (I := I) (M := M) g r s α
  set M_F : ℝ := max M_F_in M_F_out with hM_F_def
  have hM_F_nn : 0 ≤ M_F := le_max_of_le_left hM_F_in_nn
  have hM_F_input :
      ∀ (S : SmoothCcTensor g r s) {b : M},
        b ∈ tsupport (fun x : M =>
            ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) →
        ∀ k : Fin r,
          ‖chartTensorRSInputSlotCorrection (I := I) r s g α
              (fun b' => S.toSection b') (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j) b k‖ ≤
            M_F * ‖S.toSection b‖ := by
    intro S b hb k
    have h_orig := hM_F_in_le (fun b' => S.toSection b') (b := b) hb j k
    exact h_orig.trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have hM_F_output :
      ∀ (S : SmoothCcTensor g r s) {b : M},
        b ∈ tsupport (fun x : M =>
            ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) →
        ∀ l : Fin s,
          ‖chartTensorRSOutputSlotCorrection (I := I) r s g α
              (fun b' => S.toSection b') (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j) b l‖ ≤
            M_F * ‖S.toSection b‖ := by
    intro S b hb l
    have h_orig := hM_F_out_le (fun b' => S.toSection b') (b := b) hb j l
    exact h_orig.trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  have hK_S_bound :
      ∀ (S : SmoothCcTensor g r s) {b : M},
        b ∈ tsupport (fun x : M =>
            ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) →
        ‖S.toSection b‖ ^ 2 ≤
          (1 : ℝ) * tensorInnerPointwise (I := I) (M := M) g r s b
            (S.toFun b) (S.toFun b) := by
    intro S b _hb
    rw [one_mul]
    have h_inner : (⟪S.toSection b, S.toSection b⟫_ℝ : ℝ) =
        tensorInnerPointwise (I := I) (M := M) g r s b
          (S.toFun b) (S.toFun b) := by
      change DifferentialGeometry.Tensor.TensorRSRiemannianBundle.tensorRSRiemannianInnerCLM
          (I := I) (M := M) g r s b (S.toSection b) (S.toSection b) = _
      rw [DifferentialGeometry.Tensor.TensorRSRiemannianBundle.tensorRSRiemannianInnerCLM_apply]
      rfl
    rw [← h_inner, real_inner_self_eq_norm_sq]
  set C : ℝ := ((r : ℝ) + (s : ℝ)) * M_F ^ 2 with hC_def
  have hC_nn : 0 ≤ C := by rw [hC_def]; positivity
  have h_pt : ∀ (T : SmoothCcTensor g r s) {b : M},
      b ∈ tsupport (fun x : M =>
          ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) →
      ((∑ k : Fin r, ‖chartTensorRSInputSlotCorrection (I := I) r s g α
            (fun b' => T.toSection b') (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j) b k‖ ^ 2) +
        (∑ l : Fin s, ‖chartTensorRSOutputSlotCorrection (I := I) r s g α
            (fun b' => T.toSection b') (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j) b l‖ ^ 2)) ≤
        C * tensorInnerPointwise (I := I) (M := M) g r s b
          (T.toFun b) (T.toFun b) := by
    intro T b hb
    have h_sec : ‖T.toSection b‖ ^ 2 ≤
        (1 : ℝ) * tensorInnerPointwise (I := I) (M := M) g r s b
          (T.toFun b) (T.toFun b) := hK_S_bound T hb
    have h_in_each : ∀ k : Fin r,
        ‖chartTensorRSInputSlotCorrection (I := I) r s g α
            (fun b' => T.toSection b') (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j) b k‖ ^ 2 ≤
          M_F ^ 2 * ‖T.toSection b‖ ^ 2 := by
      intro k
      have hbnd := hM_F_input T hb k
      have hLHS_nn : 0 ≤ ‖chartTensorRSInputSlotCorrection (I := I) r s g α
          (fun b' => T.toSection b') (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j) b k‖ :=
        norm_nonneg _
      have := mul_self_le_mul_self hLHS_nn hbnd
      nlinarith [this, sq_nonneg M_F, norm_nonneg (T.toSection b)]
    have h_out_each : ∀ l : Fin s,
        ‖chartTensorRSOutputSlotCorrection (I := I) r s g α
            (fun b' => T.toSection b') (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j) b l‖ ^ 2 ≤
          M_F ^ 2 * ‖T.toSection b‖ ^ 2 := by
      intro l
      have hbnd := hM_F_output T hb l
      have hLHS_nn : 0 ≤ ‖chartTensorRSOutputSlotCorrection (I := I) r s g α
          (fun b' => T.toSection b') (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j) b l‖ :=
        norm_nonneg _
      have := mul_self_le_mul_self hLHS_nn hbnd
      nlinarith [this, sq_nonneg M_F, norm_nonneg (T.toSection b)]
    have h_in_sum : (∑ k : Fin r,
          ‖chartTensorRSInputSlotCorrection (I := I) r s g α
              (fun b' => T.toSection b') (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j) b k‖ ^ 2) ≤
        (r : ℝ) * (M_F ^ 2 * ‖T.toSection b‖ ^ 2) := by
      have h_le := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin r)))
        (fun k _ => h_in_each k)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h_le
      exact h_le
    have h_out_sum : (∑ l : Fin s,
          ‖chartTensorRSOutputSlotCorrection (I := I) r s g α
              (fun b' => T.toSection b') (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j) b l‖ ^ 2) ≤
        (s : ℝ) * (M_F ^ 2 * ‖T.toSection b‖ ^ 2) := by
      have h_le := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin s)))
        (fun l _ => h_out_each l)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h_le
      exact h_le
    have hQ_nn : 0 ≤ tensorInnerPointwise (I := I) (M := M) g r s b
        (T.toFun b) (T.toFun b) :=
      tensorInnerPointwise_nonneg (I := I) (M := M) g r s b _
    have h_secSq : ‖T.toSection b‖ ^ 2 ≤
        tensorInnerPointwise (I := I) (M := M) g r s b (T.toFun b) (T.toFun b) := by
      rw [one_mul] at h_sec; exact h_sec
    have h_MF_sq_nn : 0 ≤ M_F ^ 2 := sq_nonneg _
    have h_rs_nn : 0 ≤ (r : ℝ) + (s : ℝ) := by positivity
    calc (∑ k : Fin r,
            ‖chartTensorRSInputSlotCorrection (I := I) r s g α
                (fun b' => T.toSection b') (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j) b k‖ ^ 2) +
          (∑ l : Fin s,
            ‖chartTensorRSOutputSlotCorrection (I := I) r s g α
                (fun b' => T.toSection b') (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j) b l‖ ^ 2)
        ≤ (r : ℝ) * (M_F ^ 2 * ‖T.toSection b‖ ^ 2) +
            (s : ℝ) * (M_F ^ 2 * ‖T.toSection b‖ ^ 2) :=
          add_le_add h_in_sum h_out_sum
      _ = ((r : ℝ) + (s : ℝ)) * M_F ^ 2 * ‖T.toSection b‖ ^ 2 := by ring
      _ ≤ ((r : ℝ) + (s : ℝ)) * M_F ^ 2 *
            tensorInnerPointwise (I := I) (M := M) g r s b (T.toFun b) (T.toFun b) :=
          mul_le_mul_of_nonneg_left h_secSq
            (mul_nonneg h_rs_nn h_MF_sq_nn)
      _ = C * tensorInnerPointwise (I := I) (M := M) g r s b
            (T.toFun b) (T.toFun b) := by rw [hC_def]
  refine ⟨Real.sqrt C, Real.sqrt_nonneg _, ?_⟩
  intro S
  set ρ : M → ℝ := fun x : M =>
    ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x with hρ_def
  set SumSq : M → ℝ := fun b : M =>
    (∑ k : Fin r,
        ‖chartTensorRSInputSlotCorrection (I := I) r s g α
            (fun b' => S.toCcTensor.toSection b')
            (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j) b k‖ ^ 2) +
      (∑ l : Fin s,
        ‖chartTensorRSOutputSlotCorrection (I := I) r s g α
            (fun b' => S.toCcTensor.toSection b')
            (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j) b l‖ ^ 2) with hSumSq_def
  set f : M → ℝ := fun b : M => ρ b * Real.sqrt (SumSq b) with hf_def
  set μ : Measure M := riemannianVolumeMeasure (I := I) (M := M) g with hμ_def
  have hf_meas : AEStronglyMeasurable f μ := by
    let _ : IsContinuousRiemannianBundle (TensorRSModel r s ℝ E)
        (fun b : M => TensorRSSpace r s I b) :=
      DifferentialGeometry.Tensor.TensorRSRiemannianBundleContinuous.tensorRS_isContinuousRiemannianBundle (I := I) (M := M) g r s
    have hbase : (trivializationAt (TensorRSModel r s ℝ E)
        (fun b : M => TensorRSSpace r s I b) α).baseSet = (chartAt H α).source := by
      change (trivializationAt (Tensor0SModel r ℝ E)
          (fun b : M => Tensor0SSpace r I b) α).baseSet ∩
          (trivializationAt (Tensor0SModel s ℝ E)
            (fun b : M => Tensor0SSpace s I b) α).baseSet = _
      change (trivializationAt E (TangentSpace I) α).baseSet ∩
          (trivializationAt E (TangentSpace I) α).baseSet = _
      rw [Set.inter_self]
      exact DifferentialGeometry.Integral.Measure.trivializationAt_baseSet_eq_chartAt_source α
    have hnorm_sq (V : Π b : M, TensorRSSpace r s I b)
        (hV : ContMDiffOn I 𝓘(ℝ, TensorRSModel r s ℝ E) ∞
          (fun b : M => (trivializationAt (TensorRSModel r s ℝ E)
            (fun y : M => TensorRSSpace r s I y) α ⟨b, V b⟩).2)
          (chartAt H α).source) :
        ContinuousOn (fun b : M => ‖V b‖ ^ 2) (chartAt H α).source := by
      have hsec : ContMDiffOn I (I.prod 𝓘(ℝ, TensorRSModel r s ℝ E)) ∞
          (fun b : M => TotalSpace.mk' (TensorRSModel r s ℝ E) b (V b))
          (chartAt H α).source := by
        rw [← hbase] at hV ⊢
        exact (Bundle.Trivialization.contMDiffOn_section_baseSet_iff
          (e := trivializationAt (TensorRSModel r s ℝ E)
            (fun b : M => TensorRSSpace r s I b) α)).2 hV
      have hinner : ContinuousOn (fun b : M => ⟪V b, V b⟫_ℝ)
          (chartAt H α).source :=
        hsec.continuousOn.inner_bundle hsec.continuousOn
      simpa only [real_inner_self_eq_norm_sq] using hinner
    have hsum : ContinuousOn SumSq (chartAt H α).source := by
      apply ContinuousOn.add
      · exact continuousOn_finsetSum _ (fun k _ => hnorm_sq _
          (chartTensorRSInputSlotCorrection_chartBasisVec_trivImage_contMDiffOn_chartSource
            (I := I) (M := M) g r s α (fun b => S.toCcTensor.toSection b)
            S.toCcTensor.toSection.contMDiff j k))
      · exact continuousOn_finsetSum _ (fun l _ => hnorm_sq _
          (chartTensorRSOutputSlotCorrection_chartBasisVec_trivImage_contMDiffOn_chartSource
            (I := I) (M := M) g r s α (fun b => S.toCcTensor.toSection b)
            S.toCcTensor.toSection.contMDiff j l))
    have hcont : ContinuousOn f (chartAt H α).source :=
      (chartAtlasPOU I M α).contMDiff.continuous.continuousOn.mul
        (Real.continuous_sqrt.comp_continuousOn hsum)
    have hs : MeasurableSet (tsupport ρ) := (isClosed_tsupport _).measurableSet
    have hf_indicator : f = (tsupport ρ).indicator f := by
      funext b
      by_cases hb : b ∈ tsupport ρ
      · exact (Set.indicator_of_mem hb f).symm
      · have hρ_zero : ρ b = 0 := by
          by_contra hne
          exact hb (subset_tsupport ρ hne)
        rw [Set.indicator_of_notMem hb, hf_def]
        change ρ b * Real.sqrt (SumSq b) = 0
        rw [hρ_zero, zero_mul]
    rw [hf_indicator]
    apply (aestronglyMeasurable_indicator_iff hs).2
    exact (hcont.mono (fun b hb =>
      pouTsupport_subset_baseSet (I := I) (M := M) α hb)).aestronglyMeasurable_of_isCompact
        (isClosed_tsupport _).isCompact hs
  have hSumSq_nn : ∀ b : M, 0 ≤ SumSq b := by
    intro b
    rw [hSumSq_def]
    exact add_nonneg
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have h_pt_sq : ∀ b : M, (f b) ^ 2 ≤
      C * tensorInnerPointwise (I := I) (M := M) g r s b
        (S.toCcTensor.toFun b) (S.toCcTensor.toFun b) := by
    intro b
    by_cases hb : b ∈ tsupport (fun x : M =>
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x)
    · have h_eq : (f b) ^ 2 = ρ b ^ 2 * SumSq b := by
        rw [hf_def, mul_pow,
          show Real.sqrt (SumSq b) ^ 2 = SumSq b from Real.sq_sqrt (hSumSq_nn b)]
      have h_rho_le_one : ρ b ≤ 1 := by
        rw [hρ_def]; exact (chartAtlasPOU I M).le_one α b
      have h_rho_nn : 0 ≤ ρ b := by rw [hρ_def]; exact (chartAtlasPOU I M).nonneg α b
      have h_rho_sq_le_one : ρ b ^ 2 ≤ 1 := by
        rw [sq]
        calc ρ b * ρ b ≤ 1 * 1 :=
              mul_le_mul h_rho_le_one h_rho_le_one h_rho_nn zero_le_one
          _ = 1 := by ring
      have h_sum_le : SumSq b ≤ C * tensorInnerPointwise (I := I) (M := M) g r s b
          (S.toCcTensor.toFun b) (S.toCcTensor.toFun b) := h_pt S.toCcTensor hb
      rw [h_eq]
      calc ρ b ^ 2 * SumSq b
          ≤ 1 * SumSq b :=
            mul_le_mul_of_nonneg_right h_rho_sq_le_one (hSumSq_nn b)
        _ = SumSq b := by ring
        _ ≤ C * tensorInnerPointwise (I := I) (M := M) g r s b
              (S.toCcTensor.toFun b) (S.toCcTensor.toFun b) := h_sum_le
    · have h_rho_zero : ρ b = 0 := by
        rw [hρ_def]; by_contra hne; exact hb (subset_tsupport _ hne)
      have hzero : (f b) ^ 2 = 0 := by
        change (ρ b * Real.sqrt (SumSq b)) ^ 2 = 0
        rw [h_rho_zero]; ring
      rw [hzero]
      exact mul_nonneg hC_nn
        (tensorInnerPointwise_nonneg (I := I) (M := M) g r s b _)
  exact (eLpNorm_two_le_of_tensorInner g r s S.toCcTensor hf_meas hC_nn h_pt_sq).trans
    (mul_le_mul' le_rfl S.ofReal_tensorL2Norm_le)

end ChristoffelAtomsRiemannian

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry

end
