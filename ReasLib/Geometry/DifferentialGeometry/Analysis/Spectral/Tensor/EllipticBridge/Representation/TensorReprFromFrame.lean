/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.MeasureTheory.Function.LpSpace.FinsetSum
import ReasLib.MeasureTheory.Function.LpSpace.LinearMap
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.Manifold.Measure.UniformChartComparison
import ReasLib.MeasureTheory.Function.LpSpace.Multiplier
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.Estimates.ChartComponent.ComponentL2BoundUniform
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.Estimates.ChristoffelCorrection.ChristoffelBound
import ReasLib.Geometry.DifferentialGeometry.Analysis.Integration.Measure.Chart.MeasureComparison
import ReasLib.Geometry.DifferentialGeometry.Analysis.Integration.L2.Hilbert.Defs
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.Topology.UniformSpace.Completion
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Operator.Extend
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal NNReal BigOperators Matrix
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

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
/-- Common L² control of a raw tensor component multiplied by a continuous weight
supported on a compact part of the chart. The weight can be a cutoff or any of
its coordinate derivatives. -/
theorem eLpNorm_chartWeight_mul_raw_le_uniform
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    {K : Set M} (hK : IsCompact K) (hs : K ⊆ (chartAt H α).source)
    {a : EuclN → ℝ} (ha : ContinuousOn a (toEuclidean '' (extChartAt I α '' K)))
    (hz : ∀ y, y ∉ toEuclidean '' (extChartAt I α '' K) → a y = 0) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (S : SmoothCcTensor g r s)
        (Idx : Fin r → Fin (Module.finrank ℝ E))
        (Jdx : Fin s → Fin (Module.finrank ℝ E)),
        eLpNorm (fun y => a y *
            chartPushedRaw I α (tensorChartComponentRaw g r s S α Idx Jdx) y)
            2 (chartLebesgueMeasure (I := I) α) ≤ ENNReal.ofReal C * ENNReal.ofReal ‖S‖ := by
  classical
  let L := toEuclidean '' (extChartAt I α '' K)
  have hL : IsCompact L :=
    (image_extChartAt_compact_subset_target_of_subset (I := I) hK hs).1.image
      (toEuclidean (E := E)).continuous
  obtain ⟨A, hA, hmul⟩ := hL.exists_eLpNorm_smul_le_of_ae_zero_off (E := ℝ) hL.measurableSet ha
  obtain ⟨B, hB, hpush⟩ :=
    eLpNorm_chartPushedRaw_le_const_mul_eLpNorm_riemannianMeasure_uniform_of_subset
      (p := 2) g α hK hs (by norm_num) (by norm_num)
  obtain ⟨D, hD, hraw⟩ := eLpNorm_indicator_raw_le_uniform_on_compact g r s α hK
    (by rw [trivializationAt_baseSet_eq_chartAt_source]; exact hs)
  refine ⟨A * (B * D), mul_nonneg hA.le (mul_nonneg hB.le hD), fun S Idx Jdx => ?_⟩
  let u := tensorChartComponentRaw g r s S α Idx Jdx
  have hc : ContinuousOn u K :=
    (tensorChartComponentRaw_contMDiffOn_chart_source g r s S α Idx Jdx).continuousOn.mono hs
  have hm : Measurable (K.indicator u) := by
    exact hc.measurable_piecewise continuousOn_const hK.measurableSet
  have ht : tsupport (K.indicator u) ⊆ K := by
    refine closure_minimal ?_ hK.isClosed
    exact fun x hx => Classical.byContradiction fun ho => hx (Set.indicator_of_notMem ho _)
  have hb := hpush hm ht
  rw [chartPushedRaw_indicator α hs] at hb
  have heq : (fun y => a y * chartPushedRaw I α u y) =
      fun y => a y • L.indicator (chartPushedRaw I α u) y := by
    funext y
    by_cases hy : y ∈ L
    · rw [Set.indicator_of_mem hy, smul_eq_mul]
    · rw [hz y hy, zero_mul, zero_smul]
  rw [heq, ENNReal.ofReal_mul hA.le, ENNReal.ofReal_mul hB.le, mul_assoc, mul_assoc]
  refine (hmul _ _ _ (.of_forall fun _ hy => Set.indicator_of_notMem hy _)).trans ?_
  exact mul_le_mul' le_rfl (hb.trans (mul_le_mul' le_rfl (hraw S Idx Jdx)))

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem localizedTensorChartComponent_eLpNorm_le_uniform
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M) (χ : C^∞⟮I, M; ℝ⟯)
    (hs : tsupport (χ : M → ℝ) ⊆ (chartAt H α).source) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (S : SmoothCcTensor g r s)
        (Idx : Fin r → Fin (Module.finrank ℝ E))
        (Jdx : Fin s → Fin (Module.finrank ℝ E)),
        eLpNorm (localizedTensorChartComponent g r s α χ Idx Jdx S)
            2 (chartLebesgueMeasure (I := I) α) ≤ ENNReal.ofReal C * ENNReal.ofReal ‖S‖ := by
  have hc : ContinuousOn (chartPushedRaw I α χ) (chartTargetEuclid (I := I) α) := by
    apply (χ.contMDiff.continuous.comp_continuousOn (continuousOn_symm_toEuclideanSymm (I := I) α)).congr
    exact fun _ hy => chartPushedRaw_apply_of_mem α χ hy
  simp_rw [localizedTensorChartComponent_apply]
  exact eLpNorm_chartWeight_mul_raw_le_uniform g r s α (isClosed_tsupport _).isCompact hs
    (hc.mono (image_toEuclidean_extChartAt_tsupport_subset_chartTargetEuclid (I := I) hs))
    (fun _ hy => image_eq_zero_of_notMem_tsupport fun h =>
      hy (tsupport_chartPushedRaw_subset_image (I := I) hs h))

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem localizedTensorChartComponent_memLp
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M) (χ : C^∞⟮I, M; ℝ⟯)
    (hs : tsupport (χ : M → ℝ) ⊆ (chartAt H α).source)
    (S : SmoothCcTensor g r s)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E)) :
    MemLp (localizedTensorChartComponent g r s α χ Idx Jdx S) 2
      (chartLebesgueMeasure (I := I) α) := by
  obtain ⟨_, _, h⟩ := localizedTensorChartComponent_eLpNorm_le_uniform g r s α χ hs
  exact (h S Idx Jdx).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem tensorChartComponent_eLpNorm_le_uniform
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (S : SmoothCcTensor g r s)
        (Idx : Fin r → Fin (Module.finrank ℝ E))
        (Jdx : Fin s → Fin (Module.finrank ℝ E)),
        eLpNorm (tensorChartComponent (I := I) (M := M) g r s S α Idx Jdx) 2
            (chartLebesgueMeasure (I := I) (M := M) α) ≤
          ENNReal.ofReal C * ENNReal.ofReal ‖S‖ := by
  exact localizedTensorChartComponent_eLpNorm_le_uniform g r s α (chartAtlasPOU I M α)
    (chartAtlasPOU_isSubordinate (I := I) (M := M) α)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem tensorChartComponent_memLp
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E)) :
    MemLp (tensorChartComponent (I := I) (M := M) g r s S α Idx Jdx) 2
      (chartLebesgueMeasure (I := I) (M := M) α) := by
  exact localizedTensorChartComponent_memLp g r s α (chartAtlasPOU I M α)
    (chartAtlasPOU_isSubordinate (I := I) (M := M) α) S Idx Jdx

def smoothToTensorL2 (g : SmoothRiemannianMetric I M) (r s : ℕ) :
    SmoothCcTensor g r s →L[ℝ] TensorL2 r s g :=
  UniformSpace.Completion.toComplL

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
@[simp] lemma smoothToTensorL2_apply
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) :
    smoothToTensorL2 (I := I) (M := M) g r s S = (S : TensorL2 r s g) := rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
lemma denseRange_smoothToTensorL2
    (g : SmoothRiemannianMetric I M) (r s : ℕ) :
    DenseRange (smoothToTensorL2 (I := I) (M := M) g r s) := by
  rw [show (smoothToTensorL2 (I := I) (M := M) g r s :
        SmoothCcTensor g r s → TensorL2 r s g) =
      ((↑) : SmoothCcTensor g r s →
        UniformSpace.Completion (SmoothCcTensor g r s)) from
      UniformSpace.Completion.coe_toComplL]
  exact UniformSpace.Completion.denseRange_coe

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
lemma isUniformInducing_smoothToTensorL2
    (g : SmoothRiemannianMetric I M) (r s : ℕ) :
    IsUniformInducing (smoothToTensorL2 (I := I) (M := M) g r s) := by
  rw [show (smoothToTensorL2 (I := I) (M := M) g r s :
        SmoothCcTensor g r s → TensorL2 r s g) =
      ((↑) : SmoothCcTensor g r s →
        UniformSpace.Completion (SmoothCcTensor g r s)) from
      UniformSpace.Completion.coe_toComplL]
  exact UniformSpace.Completion.isUniformInducing_coe (SmoothCcTensor g r s)

/-- The localized coordinate projection before completion. -/
def localizedTensorChartComponentCLM
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M) (χ : C^∞⟮I, M; ℝ⟯)
    (hs : tsupport (χ : M → ℝ) ⊆ (chartAt H α).source)
    (P : TensorCompIdx (E := E) r s) :
    SmoothCcTensor g r s →L[ℝ] Lp ℝ 2 (chartLebesgueMeasure (I := I) α) :=
  let h := localizedTensorChartComponent_eLpNorm_le_uniform g r s α χ hs
  (localizedTensorChartComponent g r s α χ P.1 P.2).toLpCLM
    (fun S => localizedTensorChartComponent_memLp g r s α χ hs S P.1 P.2)
    h.choose_spec.1 (fun S => h.choose_spec.2 S P.1 P.2)

/-- Extension of a localized coordinate projection to the intrinsic L² completion. -/
def localizedTensorL2ChartComponentCLM
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M) (χ : C^∞⟮I, M; ℝ⟯)
    (hs : tsupport (χ : M → ℝ) ⊆ (chartAt H α).source)
    (P : TensorCompIdx (E := E) r s) :
    TensorL2 r s g →L[ℝ] Lp ℝ 2 (chartLebesgueMeasure (I := I) α) :=
  (localizedTensorChartComponentCLM g r s α χ hs P).extend (smoothToTensorL2 g r s)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem localizedTensorL2ChartComponentCLM_coe
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M) (χ : C^∞⟮I, M; ℝ⟯)
    (hs : tsupport (χ : M → ℝ) ⊆ (chartAt H α).source)
    (P : TensorCompIdx (E := E) r s) (S : SmoothCcTensor g r s) :
    localizedTensorL2ChartComponentCLM g r s α χ hs P (S : TensorL2 r s g) =
      (localizedTensorChartComponent_memLp g r s α χ hs S P.1 P.2).toLp _ := by
  exact ContinuousLinearMap.extend_eq (localizedTensorChartComponentCLM g r s α χ hs P)
    (e := smoothToTensorL2 g r s) (denseRange_smoothToTensorL2 g r s)
    (isUniformInducing_smoothToTensorL2 g r s) S

def tensorL2ChartComponent
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (u : TensorL2 r s g) (α : M)
    (P₀ : TensorCompIdx (E := E) r s) :
    Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α) :=
  localizedTensorL2ChartComponentCLM g r s α (chartAtlasPOU I M α)
    (chartAtlasPOU_isSubordinate (I := I) (M := M) α) P₀ u

def tensorL2ChartComponentCLM
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (P₀ : TensorCompIdx (E := E) r s) :
    TensorL2 r s g →L[ℝ] Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α) :=
  localizedTensorL2ChartComponentCLM g r s α (chartAtlasPOU I M α)
    (chartAtlasPOU_isSubordinate (I := I) (M := M) α) P₀

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
@[simp] lemma tensorL2ChartComponentCLM_apply
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (P₀ : TensorCompIdx (E := E) r s)
    (u : TensorL2 r s g) :
    tensorL2ChartComponentCLM (I := I) (M := M) g r s α P₀ u =
      tensorL2ChartComponent (I := I) (M := M) g r s u α P₀ := rfl

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem tensorL2ChartComponent_smoothToTensorL2_eq
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) (α : M)
    (P₀ : TensorCompIdx (E := E) r s) :
    tensorL2ChartComponent (I := I) (M := M) g r s
        (S : TensorL2 r s g) α P₀ =
      (tensorChartComponent_memLp (I := I) (M := M)
        g r s S α P₀.1 P₀.2).toLp
        (tensorChartComponent (I := I) (M := M) g r s S α P₀.1 P₀.2) := by
  exact localizedTensorL2ChartComponentCLM_coe g r s α (chartAtlasPOU I M α)
    (chartAtlasPOU_isSubordinate (I := I) (M := M) α) P₀ S

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem tensorL2ChartComponent_smoothToTensorL2_coeFn
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) (α : M)
    (P₀ : TensorCompIdx (E := E) r s) :
    ((tensorL2ChartComponent (I := I) (M := M) g r s
        (S : TensorL2 r s g) α P₀ :
        Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) =ᵐ[
        chartLebesgueMeasure (I := I) (M := M) α]
      tensorChartComponent (I := I) (M := M) g r s S α P₀.1 P₀.2 := by
  rw [tensorL2ChartComponent_smoothToTensorL2_eq (I := I) (M := M)
    g r s S α P₀]
  exact MemLp.coeFn_toLp _

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
@[simp] theorem tensorL2ChartComponent_zero
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (P₀ : TensorCompIdx (E := E) r s) :
    tensorL2ChartComponent (I := I) (M := M) g r s
        (0 : TensorL2 r s g) α P₀ = 0 := by
  rw [← tensorL2ChartComponentCLM_apply (I := I) (M := M) g r s α P₀]
  exact map_zero _

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem tensorL2ChartComponent_add
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (u v : TensorL2 r s g) (α : M)
    (P₀ : TensorCompIdx (E := E) r s) :
    tensorL2ChartComponent (I := I) (M := M) g r s (u + v) α P₀ =
      tensorL2ChartComponent (I := I) (M := M) g r s u α P₀ +
        tensorL2ChartComponent (I := I) (M := M) g r s v α P₀ := by
  rw [← tensorL2ChartComponentCLM_apply (I := I) (M := M) g r s α P₀,
    ← tensorL2ChartComponentCLM_apply (I := I) (M := M) g r s α P₀ u,
    ← tensorL2ChartComponentCLM_apply (I := I) (M := M) g r s α P₀ v]
  exact map_add _ u v

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem tensorL2ChartComponent_smul
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (c : ℝ) (u : TensorL2 r s g) (α : M)
    (P₀ : TensorCompIdx (E := E) r s) :
    tensorL2ChartComponent (I := I) (M := M) g r s (c • u) α P₀ =
      c • tensorL2ChartComponent (I := I) (M := M) g r s u α P₀ := by
  rw [← tensorL2ChartComponentCLM_apply (I := I) (M := M) g r s α P₀,
    ← tensorL2ChartComponentCLM_apply (I := I) (M := M) g r s α P₀ u]
  exact map_smul _ c u

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem continuous_tensorL2ChartComponent
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (P₀ : TensorCompIdx (E := E) r s) :
    Continuous (fun u : TensorL2 r s g =>
      tensorL2ChartComponent (I := I) (M := M) g r s u α P₀) := by
  have h : (fun u : TensorL2 r s g =>
      tensorL2ChartComponent (I := I) (M := M) g r s u α P₀) =
      (tensorL2ChartComponentCLM (I := I) (M := M) g r s α P₀) := by
    funext u
    rw [tensorL2ChartComponentCLM_apply]
  rw [h]
  exact (tensorL2ChartComponentCLM (I := I) (M := M) g r s α P₀).continuous

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry

end
