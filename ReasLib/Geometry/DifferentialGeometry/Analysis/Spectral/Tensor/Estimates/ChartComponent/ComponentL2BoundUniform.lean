/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.MeasureTheory.Function.LpSeminorm.Power
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.Estimates.ChartComponent.ComponentL2Bound
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.ChartTensor.Components.Defs
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.NormEstimates.NormComparison
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.TrivProj.ChartTwistIdentity
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.ChartTensor.Inner.InnerBridge
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.ChartTensor.InnerBounds.InnerLowerBound
import ReasLib.Geometry.DifferentialGeometry.Analysis.Integration.L2.SmoothSections.Integrability
import ReasLib.Geometry.DifferentialGeometry.Analysis.Integration.L2.Pairing.Defs
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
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

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
lemma chartTensorInner_tensorTrivProj_eq_tensorInner_toFun
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (S : SmoothCcTensor g r s) {b : M}
    (hb : b ∈ (trivializationAt E (TangentSpace I) α).baseSet) :
    chartTensorInnerPointwiseRsModel (I := I) (M := M) g r s α b
        (tensorTrivProj (I := I) (M := M) g r s S α b)
        (tensorTrivProj (I := I) (M := M) g r s S α b) =
      tensorInnerPointwise (I := I) (M := M) g r s b
        (S.toFun b) (S.toFun b) := by
  classical
  rw [chartTensorInnerPointwise_rs_model_eq_tensorInnerPointwise
    (I := I) (M := M) g r s α hb _ _]
  rw [tensorTrivProj_eq_chartRSTwistInv_toFun (I := I) (M := M) g r s α S hb]
  rw [chartRSTwist_chartRSTwistInv (I := I) (M := M) α hb r s (S.toFun b)]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
lemma tensorTrivProj_norm_sq_le_const_mul_tensorInner_on_compact
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    {K : Set M} (hK : IsCompact K)
    (hs : K ⊆ (trivializationAt E (TangentSpace I) α).baseSet) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (S : SmoothCcTensor g r s) (b : M), b ∈ K →
      ‖tensorTrivProj g r s S α b‖ ^ 2 ≤
        D * tensorInnerPointwise g r s b (S.toFun b) (S.toFun b) := by
  obtain ⟨D, hD, h⟩ :=
    chartTrivializationNorm_le_const_mul_chartTensorInnerPointwise_rs_model_on_compact
      g r s α hK hs
  refine ⟨D, hD, fun S b hb => ?_⟩
  have h' := h b hb (tensorTrivProj g r s S α b)
  rwa [chartTensorInner_tensorTrivProj_eq_tensorInner_toFun g r s α S (hs hb)] at h'

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
lemma tensorTrivProj_norm_sq_le_const_mul_tensorInner
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (S : SmoothCcTensor g r s) (b : M),
        b ∈ tsupport (fun x : M =>
            ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) →
          ‖tensorTrivProj (I := I) (M := M) g r s S α b‖ ^ 2 ≤
            K * tensorInnerPointwise (I := I) (M := M) g r s b
              (S.toFun b) (S.toFun b) := by
  exact tensorTrivProj_norm_sq_le_const_mul_tensorInner_on_compact g r s α
    (pouTsupport_isCompact (I := I) α) (pouTsupport_subset_baseSet (I := I) α)

noncomputable def chartComponentProjectionUniformBound (r s : ℕ) : ℝ :=
  ∑ p : (Fin r → Fin (Module.finrank ℝ E)) ×
        (Fin s → Fin (Module.finrank ℝ E)),
    ‖tensorChartComponentProjection (E := E) r s p.1 p.2‖

omit [NeZero (Module.finrank ℝ E)] in
lemma chartComponentProjectionUniformBound_nonneg (r s : ℕ) :
    0 ≤ chartComponentProjectionUniformBound (E := E) r s :=
  Finset.sum_nonneg (fun _ _ => norm_nonneg _)

omit [NeZero (Module.finrank ℝ E)] in
lemma tensorChartComponentProjection_norm_le_uniform (r s : ℕ)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E)) :
    ‖tensorChartComponentProjection (E := E) r s Idx Jdx‖ ≤
      chartComponentProjectionUniformBound (E := E) r s := by
  simpa only [chartComponentProjectionUniformBound] using Finset.single_le_sum
    (f := fun p : (Fin r → Fin (Module.finrank ℝ E)) × (Fin s → Fin (Module.finrank ℝ E)) =>
      ‖tensorChartComponentProjection (E := E) r s p.1 p.2‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_univ (Idx, Jdx))

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
/-- On a compact part of a chart one constant works for all tensor components. -/
lemma tensorChartComponentRaw_sq_le_const_mul_tensorInner_on_compact
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    {K : Set M} (hK : IsCompact K)
    (hs : K ⊆ (trivializationAt E (TangentSpace I) α).baseSet) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (S : SmoothCcTensor g r s)
        (Idx : Fin r → Fin (Module.finrank ℝ E))
        (Jdx : Fin s → Fin (Module.finrank ℝ E))
        (b : M),
        b ∈ K →
        (tensorChartComponentRaw (I := I) (M := M)
            g r s S α Idx Jdx b) ^ 2 ≤
          C * tensorInnerPointwise (I := I) (M := M) g r s b
            (S.toFun b) (S.toFun b) := by
  obtain ⟨D, hD, h⟩ := tensorTrivProj_norm_sq_le_const_mul_tensorInner_on_compact g r s α hK hs
  let B := chartComponentProjectionUniformBound (E := E) r s
  refine ⟨B ^ 2 * D, mul_nonneg (sq_nonneg _) hD, fun S Idx Jdx b hb => ?_⟩
  let P := tensorChartComponentProjection (E := E) r s Idx Jdx
  let T := tensorTrivProj g r s S α b
  have hp : ‖P T‖ ≤ B * ‖T‖ :=
    (P.le_opNorm T).trans (mul_le_mul_of_nonneg_right
      (tensorChartComponentProjection_norm_le_uniform (E := E) r s Idx Jdx) (norm_nonneg _))
  have hp₂ := pow_le_pow_left₀ (norm_nonneg _) hp 2
  rw [Real.norm_eq_abs, sq_abs, mul_pow] at hp₂
  rw [mul_assoc]
  exact hp₂.trans (mul_le_mul_of_nonneg_left (h S b hb) (sq_nonneg _))

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
lemma tensorChartComponentRaw_sq_le_const_mul_tensorInner
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (S : SmoothCcTensor g r s)
        (Idx : Fin r → Fin (Module.finrank ℝ E))
        (Jdx : Fin s → Fin (Module.finrank ℝ E))
        (b : M),
        b ∈ tsupport (fun x : M =>
            ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) →
        (tensorChartComponentRaw (I := I) (M := M)
            g r s S α Idx Jdx b) ^ 2 ≤
          C * tensorInnerPointwise (I := I) (M := M) g r s b
            (S.toFun b) (S.toFun b) := by
  exact tensorChartComponentRaw_sq_le_const_mul_tensorInner_on_compact g r s α
    (pouTsupport_isCompact (I := I) α) (pouTsupport_subset_baseSet (I := I) α)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
lemma localized_tensorChartComponentRaw_sq_le
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    {K : Set M} (hK : IsCompact K)
    (hs : K ⊆ (trivializationAt E (TangentSpace I) α).baseSet)
    (χ : M → ℝ) (hz : ∀ b, b ∉ K → χ b = 0) (hl : ∀ b, |χ b| ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (S : SmoothCcTensor g r s)
        (Idx : Fin r → Fin (Module.finrank ℝ E))
        (Jdx : Fin s → Fin (Module.finrank ℝ E))
        (b : M),
        (χ b * tensorChartComponentRaw g r s S α Idx Jdx b) ^ 2 ≤
          C * tensorInnerPointwise g r s b (S.toFun b) (S.toFun b) := by
  obtain ⟨C, hC, h⟩ := tensorChartComponentRaw_sq_le_const_mul_tensorInner_on_compact g r s α hK hs
  refine ⟨C, hC, fun S Idx Jdx b => ?_⟩
  by_cases hb : b ∈ K
  · rw [mul_pow]
    exact (mul_le_of_le_one_left (sq_nonneg _)
      ((sq_le_one_iff_abs_le_one _).mpr (hl b))).trans (h S Idx Jdx b hb)
  · rw [hz b hb, zero_mul, zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg hC (tensorInnerPointwise_nonneg g r s b _)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
lemma tensorChartComponentScalar_sq_le_const_mul_tensorInner
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (S : SmoothCcTensor g r s)
        (Idx : Fin r → Fin (Module.finrank ℝ E))
        (Jdx : Fin s → Fin (Module.finrank ℝ E))
        (b : M),
        (tensorChartComponentScalar (I := I) (M := M)
            g r s S α Idx Jdx b) ^ 2 ≤
          C * tensorInnerPointwise (I := I) (M := M) g r s b
            (S.toFun b) (S.toFun b) := by
  exact localized_tensorChartComponentRaw_sq_le g r s α
    (pouTsupport_isCompact (I := I) α) (pouTsupport_subset_baseSet (I := I) α)
    (chartAtlasPOU I M α) (fun _ hb => image_eq_zero_of_notMem_tsupport hb)
    (fun b => (abs_of_nonneg ((chartAtlasPOU I M).nonneg α b)).trans_le
      ((chartAtlasPOU I M).le_one α b))

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [CompactSpace M] in
lemma eLpNorm_two_le_of_tensorInner
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (S : SmoothCcTensor g r s)
    {f : M → ℝ} {C : ℝ} (hf : AEStronglyMeasurable f (riemannianVolumeMeasure I M g))
    (hC : 0 ≤ C)
    (h : ∀ b, f b ^ 2 ≤ C * tensorInnerPointwise g r s b (S.toFun b) (S.toFun b)) :
    eLpNorm f 2 (riemannianVolumeMeasure I M g) ≤
      ENNReal.ofReal (Real.sqrt C) * ENNReal.ofReal (tensorL2Norm g r s S.toFun) := by
  apply eLpNorm_two_le_of_sq_le_mul_integrable hf
    (SmoothCcTensor.integrable_inner_cross (g := g) (r := r) (s := s) S S)
    (.of_forall fun b => tensorInnerPointwise_nonneg g r s b _) hC
  exact .of_forall fun b => by simpa only [Real.norm_eq_abs, sq_abs] using h b

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [CompactSpace M] in
theorem eLpNorm_indicator_raw_le_uniform_on_compact
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    {K : Set M} (hK : IsCompact K)
    (hs : K ⊆ (trivializationAt E (TangentSpace I) α).baseSet) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (S : SmoothCcTensor g r s)
        (Idx : Fin r → Fin (Module.finrank ℝ E))
        (Jdx : Fin s → Fin (Module.finrank ℝ E)),
        eLpNorm (K.indicator (tensorChartComponentRaw g r s S α Idx Jdx)) 2
            (riemannianVolumeMeasure I M g) ≤
          ENNReal.ofReal C * ENNReal.ofReal (tensorL2Norm g r s S.toFun) := by
  obtain ⟨C, hC, h⟩ := tensorChartComponentRaw_sq_le_const_mul_tensorInner_on_compact g r s α hK hs
  refine ⟨Real.sqrt C, Real.sqrt_nonneg _, fun S Idx Jdx => ?_⟩
  refine eLpNorm_two_le_of_tensorInner g r s S ?_ hC ?_
  · rw [trivializationAt_baseSet_eq_chartAt_source] at hs
    exact (aestronglyMeasurable_indicator_iff hK.measurableSet).mpr
      (((tensorChartComponentRaw_contMDiffOn_chart_source g r s S α Idx Jdx).continuousOn.mono
        hs).aestronglyMeasurable hK.measurableSet)
  · intro b
    by_cases hb : b ∈ K
    · rw [Set.indicator_of_mem hb]
      exact h S Idx Jdx b hb
    · rw [Set.indicator_of_notMem hb, zero_pow (by decide : 2 ≠ 0)]
      exact mul_nonneg hC (tensorInnerPointwise_nonneg g r s b _)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem tensorChartComponentScalar_eLpNorm_le_uniform
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (S : SmoothCcTensor g r s)
        (Idx : Fin r → Fin (Module.finrank ℝ E))
        (Jdx : Fin s → Fin (Module.finrank ℝ E)),
        eLpNorm (tensorChartComponentScalar (I := I) (M := M)
              g r s S α Idx Jdx) 2
            (riemannianVolumeMeasure (I := I) (M := M) g) ≤
          ENNReal.ofReal C *
            ENNReal.ofReal
              (tensorL2Norm (I := I) (M := M) g r s S.toFun) := by
  obtain ⟨C, hC, h⟩ := tensorChartComponentScalar_sq_le_const_mul_tensorInner g r s α
  refine ⟨Real.sqrt C, Real.sqrt_nonneg _, fun S Idx Jdx => ?_⟩
  exact eLpNorm_two_le_of_tensorInner g r s S
    (tensorChartComponentScalar_contMDiff g r s S α Idx Jdx).continuous.aestronglyMeasurable
    hC (h S Idx Jdx)

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry

end
