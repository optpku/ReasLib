/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.MeasureTheory.Function.LpSeminorm.Power
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.ChartTensor.InnerBounds.InnerPointwiseUpperBound
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.ChartTensor.Components.Defs
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.Estimates.ChartComponent.ComponentL2Bound
import ReasLib.Geometry.DifferentialGeometry.Analysis.Integration.Measure.Chart.Localization
import ReasLib.Geometry.DifferentialGeometry.Analysis.Integration.L2.Pairing.Defs
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
open DifferentialGeometry.TensorMetric (tensorInnerPointwise
  tensorInnerPointwise_nonneg)
open DifferentialGeometry.Geometry.Curvature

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
open DifferentialGeometry.Analysis.Sobolev.Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private noncomputable def sumScalarSq
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) (α : M) (b : M) : ℝ :=
  ∑ Idx : MIdxC E r, ∑ Jdx : MIdxC E s,
    (tensorChartComponentScalar (I := I) (M := M)
        g r s S α Idx Jdx b) ^ 2

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
private lemma sumScalarSq_nonneg (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) (α b : M) :
    0 ≤ sumScalarSq g r s S α b :=
  Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma pou_sq_tensorInner_le_sum_scalar_sq
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (S : SmoothCcTensor g r s) (b : M),
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) b) ^ 2 *
            tensorInnerPointwise g r s b (S.toFun b) (S.toFun b) ≤
          C * sumScalarSq g r s S α b := by
  classical
  obtain ⟨K, hK_nn, h_C2b⟩ :=
    exists_tensorInnerPointwise_le_tensorTrivProj_norm_sq_on_pouTsupport
      g r s α
  let C₁ := tensorChartBasisEnergy (E := E) r s
  have hC₁_nn : 0 ≤ C₁ := tensorChartBasisEnergy_nonneg r s
  refine ⟨K * C₁, mul_nonneg hK_nn hC₁_nn, ?_⟩
  intro S b
  set ρ : ℝ := (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) b with hρ_def
  set Q : ℝ := tensorInnerPointwise g r s b (S.toFun b) (S.toFun b)
  set T : TensorRSModel r s ℝ E := tensorTrivProj g r s S α b with hT_def
  set sumProj : ℝ :=
    ∑ Idx : MIdxC E r, ∑ Jdx : MIdxC E s,
      (tensorChartComponentProjection (E := E) r s Idx Jdx T) ^ 2 with hsumProj_def
  have h_sum_nn := sumScalarSq_nonneg g r s S α b
  have hQ_nn : 0 ≤ Q := tensorInnerPointwise_nonneg g r s b _
  have h_pou_norm : ρ ^ 2 * ‖T‖ ^ 2 ≤ C₁ * sumScalarSq g r s S α b := by
    have h_alg : ‖T‖ ^ 2 ≤ C₁ * sumProj :=
      tensorRSModel_norm_sq_le_basisEnergy (E := E) r s T
    have h_mul : ρ ^ 2 * ‖T‖ ^ 2 ≤ ρ ^ 2 * (C₁ * sumProj) :=
      mul_le_mul_of_nonneg_left h_alg (sq_nonneg _)
    rw [show ρ ^ 2 * (C₁ * sumProj) = C₁ * sumScalarSq g r s S α b from by
      rw [show ρ ^ 2 * (C₁ * sumProj) = C₁ * (ρ ^ 2 * sumProj) by ring]
      congr 1
      unfold sumScalarSq
      rw [hsumProj_def, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun Idx _ => ?_)
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun Jdx _ => by
        rw [show (tensorChartComponentScalar g r s S α Idx Jdx b) =
            ρ * tensorChartComponentProjection (E := E) r s Idx Jdx T from by
          change tensorChartComponentPou g r s S α Idx Jdx b = _
          unfold tensorChartComponentPou; rw [hρ_def, hT_def]; rfl]
        ring)] at h_mul
    exact h_mul
  by_cases hb : b ∈ tsupport (fun x : M =>
      ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x)
  · have h_scaled : ρ ^ 2 * Q ≤ ρ ^ 2 * (K * ‖T‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (h_C2b S b hb) (sq_nonneg _)
    nlinarith only [h_scaled, h_pou_norm, hK_nn, hC₁_nn, h_sum_nn,
      sq_nonneg ‖T‖, sq_nonneg ρ]
  · have : ρ = 0 := by by_contra hne; exact hb (subset_tsupport _ hne)
    rw [show ρ ^ 2 * Q = 0 from by rw [this]; ring]
    exact mul_nonneg (mul_nonneg hK_nn hC₁_nn) h_sum_nn

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma tensorInner_le_const_mul_sum_scalar_sq
    (g : SmoothRiemannianMetric I M) (r s : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (S : SmoothCcTensor g r s) (b : M),
        tensorInnerPointwise g r s b (S.toFun b) (S.toFun b) ≤
          C * ∑ α ∈ chartAtlasPOUFinset (I := I) (M := M),
            sumScalarSq g r s S α b := by
  classical
  set Sf : Finset M := chartAtlasPOUFinset (I := I) (M := M)
  set N : ℝ := (Sf.card : ℝ)
  have hN_nn : 0 ≤ N := Nat.cast_nonneg _
  choose Cα hCα_nn hCα_bound using fun α (_ : α ∈ Sf) =>
    pou_sq_tensorInner_le_sum_scalar_sq (E := E) g r s α
  set Cmax : ℝ := ∑ α ∈ Sf.attach, Cα α.val α.property
  have hCmax_nn : 0 ≤ Cmax :=
    Finset.sum_nonneg (fun α _ => hCα_nn α.val α.property)
  refine ⟨N * Cmax, mul_nonneg hN_nn hCmax_nn, ?_⟩
  intro S b
  set Q : ℝ := tensorInnerPointwise g r s b (S.toFun b) (S.toFun b)
  have hQ_nn : 0 ≤ Q := tensorInnerPointwise_nonneg g r s b _
  have h_CS : Q ≤ N * ∑ α ∈ Sf, ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) b) ^ 2 * Q := by
    have hbase := Finset.sum_mul_sq_le_sq_mul_sq Sf (fun _ : M => (1 : ℝ))
      (fun α : M => (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) b)
    have h_sum_one : ∑ α ∈ Sf, (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) b = 1 :=
      chartAtlasPOU_finset_sum_eq_one (I := I) (M := M) b
    have h_lhs : (∑ α ∈ Sf, (1 : ℝ) *
        (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) b) ^ 2 = 1 := by
      rw [show (∑ α ∈ Sf, (1 : ℝ) * (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) b) =
          ∑ α ∈ Sf, (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) b from
        Finset.sum_congr rfl (fun α _ => by ring), h_sum_one]; ring
    have h_rhs1 : (∑ α ∈ Sf, (1 : ℝ) ^ 2) = N := by simp [N, Sf]
    rw [h_lhs, h_rhs1] at hbase
    have h_mul := mul_le_mul_of_nonneg_right hbase hQ_nn
    rw [show N * (∑ α ∈ Sf, ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) b) ^ 2) * Q =
        N * ∑ α ∈ Sf, ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) b) ^ 2 * Q from by
      rw [mul_assoc, Finset.sum_mul]] at h_mul
    simpa [one_mul] using h_mul
  set sumSS : ℝ := ∑ α ∈ Sf, sumScalarSq g r s S α b
  have h_per_α :
      (∑ α ∈ Sf, ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) b) ^ 2 * Q) ≤
        Cmax * sumSS := by
    rw [show (∑ α ∈ Sf, ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) b) ^ 2 * Q) =
        ∑ α ∈ Sf.attach,
          ((chartAtlasPOU I M α.val : C^∞⟮I, M; ℝ⟯) b) ^ 2 * Q from
      (Finset.sum_attach _ _).symm,
      show sumSS = ∑ α ∈ Sf.attach, sumScalarSq g r s S α.val b from
        (Finset.sum_attach _ _).symm,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun α _ => ?_
    have hCα_le : Cα α.val α.property ≤ Cmax := by
      change Cα α.val α.property ≤ ∑ β ∈ Sf.attach, Cα β.val β.property
      rw [← Finset.sum_erase_add _ _ (Finset.mem_attach Sf α), add_comm]
      linarith [Finset.sum_nonneg (s := (Sf.attach).erase α)
        (f := fun β => Cα β.val β.property)
        (fun β _ => hCα_nn β.val β.property)]
    exact (hCα_bound α.val α.property S b).trans
      (mul_le_mul_of_nonneg_right hCα_le (sumScalarSq_nonneg g r s S α.val b))
  have h_combined : Q ≤ N * (Cmax * sumSS) :=
    h_CS.trans (mul_le_mul_of_nonneg_left h_per_α hN_nn)
  linarith [h_combined, (show N * (Cmax * sumSS) = N * Cmax * sumSS by ring)]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem fiber_sq_le_comps
    (g : SmoothRiemannianMetric I M) (r s : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : SmoothCcTensor g r s) (b : M),
      tensorInnerPointwise g r s b (S.toFun b) (S.toFun b) ≤
        C * ∑ α ∈ chartAtlasPOUFinset (I := I) (M := M),
          ∑ Idx : MIdxC E r, ∑ Jdx : MIdxC E s,
            (tensorChartComponentScalar (I := I) (M := M)
              g r s S α Idx Jdx b) ^ 2 := by
  simpa only [sumScalarSq] using
    tensorInner_le_const_mul_sum_scalar_sq (E := E) (I := I) (M := M) g r s

section ScalarHelpers

variable (g : SmoothRiemannianMetric I M) (r s : ℕ)
  (S : SmoothCcTensor g r s) (α : M)
  (Idx : MIdxC E r) (Jdx : MIdxC E s)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma tensorChartComponentScalar_memLp_two :
    MemLp (tensorChartComponentScalar g r s S α Idx Jdx) 2
      (riemannianVolumeMeasure (I := I) (M := M) g) := by
  let _ : IsFiniteMeasureOnCompacts (riemannianVolumeMeasure (I := I) (M := M) g) :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := I) (M := M) g
  let _ : IsFiniteMeasure (riemannianVolumeMeasure (I := I) (M := M) g) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (I := I) (M := M) g
  exact (tensorChartComponentScalar_contMDiff (I := I) (M := M)
      g r s S α Idx Jdx).continuous.memLp_of_hasCompactSupport (p := 2)
    (tensorChartComponentScalar_hasCompactSupport g r s S α Idx Jdx)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma tensorChartComponentScalar_sq_integrable :
    Integrable (fun b : M =>
      (tensorChartComponentScalar g r s S α Idx Jdx b) ^ 2)
      (riemannianVolumeMeasure (I := I) (M := M) g) := by
  have hnorm := (tensorChartComponentScalar_memLp_two (E := E) g r s S α Idx Jdx
    ).integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
  convert hnorm using 1
  funext b
  rw [Real.norm_eq_abs, sq_abs]

end ScalarHelpers

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem tensorL2Norm_sq_le_const_mul_sum_componentL2Norm_sq
    (g : SmoothRiemannianMetric I M) (r s : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (S : SmoothCcTensor g r s),
        (tensorL2Norm g r s S.toFun) ^ 2 ≤
          C *
            ∑ α ∈ chartAtlasPOUFinset (I := I) (M := M),
              ∑ Idx : MIdxC E r, ∑ Jdx : MIdxC E s,
                ((eLpNorm
                    (tensorChartComponentScalar (I := I) (M := M)
                      g r s S α Idx Jdx) 2
                    (riemannianVolumeMeasure (I := I) (M := M) g)).toReal) ^ 2 := by
  classical
  obtain ⟨C, hC_nn, h_pt⟩ := tensorInner_le_const_mul_sum_scalar_sq g r s
  refine ⟨C, hC_nn, ?_⟩
  intro S
  set μ : Measure M := riemannianVolumeMeasure (I := I) (M := M) g
  have h_inner_nn : 0 ≤ tensorL2Inner g r s S.toFun S.toFun :=
    integral_nonneg (fun b => tensorInnerPointwise_nonneg g r s b _)
  rw [show (tensorL2Norm g r s S.toFun) ^ 2 =
      tensorL2Inner g r s S.toFun S.toFun from by
    unfold tensorL2Norm; rw [sq, Real.mul_self_sqrt h_inner_nn]]
  have h_scalar_sq_int : ∀ α : M,
      Integrable (fun b : M => sumScalarSq g r s S α b) μ := fun α => by
    unfold sumScalarSq
    exact MeasureTheory.integrable_finsetSum _ (fun Idx _ =>
      MeasureTheory.integrable_finsetSum _ (fun Jdx _ =>
        tensorChartComponentScalar_sq_integrable g r s S α Idx Jdx))
  have h_int_mono :
      ∫ b, tensorInnerPointwise g r s b (S.toFun b) (S.toFun b) ∂μ ≤
      ∫ b, C *
        ∑ α ∈ chartAtlasPOUFinset (I := I) (M := M),
          sumScalarSq g r s S α b ∂μ :=
    integral_mono_of_nonneg
      (Filter.Eventually.of_forall (fun b => tensorInnerPointwise_nonneg g r s b _))
      ((MeasureTheory.integrable_finsetSum _ (fun α _ => h_scalar_sq_int α)).const_mul C)
      (Filter.Eventually.of_forall (fun b => h_pt S b))
  rw [integral_const_mul,
    MeasureTheory.integral_finsetSum _ (fun α _ => h_scalar_sq_int α)]
    at h_int_mono
  have h_int_sumScalarSq : ∀ α : M,
      ∫ b, sumScalarSq g r s S α b ∂μ =
        ∑ Idx : MIdxC E r, ∑ Jdx : MIdxC E s,
          ((eLpNorm (tensorChartComponentScalar (I := I) (M := M)
                g r s S α Idx Jdx) 2 μ).toReal) ^ 2 := fun α => by
    unfold sumScalarSq
    rw [MeasureTheory.integral_finsetSum _ (fun Idx _ =>
      MeasureTheory.integrable_finsetSum _ (fun Jdx _ =>
        tensorChartComponentScalar_sq_integrable g r s S α Idx Jdx))]
    refine Finset.sum_congr rfl (fun Idx _ => ?_)
    rw [MeasureTheory.integral_finsetSum _ (fun Jdx _ =>
      tensorChartComponentScalar_sq_integrable g r s S α Idx Jdx)]
    exact Finset.sum_congr rfl (fun Jdx _ =>
      (tensorChartComponentScalar_memLp_two g r s S α Idx Jdx).integral_sq_eq_eLpNorm_toReal_sq)
  rw [Finset.sum_congr rfl (fun α _ => h_int_sumScalarSq α)] at h_int_mono
  change tensorL2Inner g r s S.toFun S.toFun ≤ _
  unfold tensorL2Inner; exact h_int_mono

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry

end
