/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.Estimates.ChartComponent.ComponentL2BoundUniform
import ReasLib.MeasureTheory.Function.LpSeminorm.Power
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.AbstractChartPull
open DifferentialGeometry.TensorMetric
  (tensorInnerPointwise
    tensorInnerPointwise_nonneg)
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
open DifferentialGeometry.Analysis.Laplacian.TensorRegularity
open DifferentialGeometry.Analysis.Laplacian.MetricExtension hiding chartTargetEuclid
open DifferentialGeometry.Analysis.Laplacian.ChartMeasureEquiv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

private def pouWeightTsupport (α : M) : Set M :=
  tsupport (fun x : M => ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x)

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma pouWeightTsupport_isCompact (α : M) :
    IsCompact (pouWeightTsupport (I := I) (M := M) α) :=
  (isClosed_tsupport _).isCompact

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
private lemma pouWeightTsupport_subset_source (α : M) :
    pouWeightTsupport (I := I) (M := M) α ⊆ (chartAt H α).source :=
  DifferentialGeometry.Integral.Measure.chartAtlasPOU_isSubordinate I M α

private def cutoffKernelSet (α : M) : Set M :=
  (exists_compact_closed_between (pouWeightTsupport_isCompact (I := I) (M := M) α)
    (chartAt H α).open_source
    (pouWeightTsupport_subset_source (I := I) (M := M) α)).choose

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma cutoffKernelSet_isCompact (α : M) :
    IsCompact (cutoffKernelSet (I := I) (M := M) α) :=
  (exists_compact_closed_between (pouWeightTsupport_isCompact (I := I) (M := M) α)
    (chartAt H α).open_source
    (pouWeightTsupport_subset_source (I := I) (M := M) α)).choose_spec.1

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma cutoffKernelSet_isClosed (α : M) :
    IsClosed (cutoffKernelSet (I := I) (M := M) α) :=
  (exists_compact_closed_between (pouWeightTsupport_isCompact (I := I) (M := M) α)
    (chartAt H α).open_source
    (pouWeightTsupport_subset_source (I := I) (M := M) α)).choose_spec.2.1

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma pouWeightTsupport_subset_interior_cutoffKernelSet (α : M) :
    pouWeightTsupport (I := I) (M := M) α ⊆
      interior (cutoffKernelSet (I := I) (M := M) α) :=
  (exists_compact_closed_between (pouWeightTsupport_isCompact (I := I) (M := M) α)
    (chartAt H α).open_source
    (pouWeightTsupport_subset_source (I := I) (M := M) α)).choose_spec.2.2.1

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma cutoffKernelSet_subset_source (α : M) :
    cutoffKernelSet (I := I) (M := M) α ⊆ (chartAt H α).source :=
  (exists_compact_closed_between (pouWeightTsupport_isCompact (I := I) (M := M) α)
    (chartAt H α).open_source
    (pouWeightTsupport_subset_source (I := I) (M := M) α)).choose_spec.2.2.2

def chartKernelCutoff (α : M) : C^∞⟮I, M; ℝ⟯ :=
  (exists_contMDiffMap_one_nhds_of_subset_interior (n := (⊤ : ℕ∞)) I
    (isClosed_tsupport
      (fun x : M => ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x))
    (pouWeightTsupport_subset_interior_cutoffKernelSet (I := I) (M := M) α)).choose

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma chartKernelCutoff_eventually_one (α : M) :
    ∀ᶠ x in 𝓝ˢ (pouWeightTsupport (I := I) (M := M) α),
      (chartKernelCutoff (I := I) (M := M) α : M → ℝ) x = 1 :=
  (exists_contMDiffMap_one_nhds_of_subset_interior (n := (⊤ : ℕ∞)) I
    (isClosed_tsupport
      (fun x : M => ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x))
    (pouWeightTsupport_subset_interior_cutoffKernelSet
      (I := I) (M := M) α)).choose_spec.1

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma chartKernelCutoff_zero_off_cutoffKernelSet (α : M) :
    ∀ x, x ∉ cutoffKernelSet (I := I) (M := M) α →
      (chartKernelCutoff (I := I) (M := M) α : M → ℝ) x = 0 :=
  (exists_contMDiffMap_one_nhds_of_subset_interior (n := (⊤ : ℕ∞)) I
    (isClosed_tsupport
      (fun x : M => ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x))
    (pouWeightTsupport_subset_interior_cutoffKernelSet
      (I := I) (M := M) α)).choose_spec.2.1

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
lemma chartKernelCutoff_mem_Icc (α : M) :
    ∀ x, (chartKernelCutoff (I := I) (M := M) α : M → ℝ) x ∈ Set.Icc (0 : ℝ) 1 :=
  (exists_contMDiffMap_one_nhds_of_subset_interior (n := (⊤ : ℕ∞)) I
    (isClosed_tsupport
      (fun x : M => ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x))
    (pouWeightTsupport_subset_interior_cutoffKernelSet
      (I := I) (M := M) α)).choose_spec.2.2

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem chartKernelCutoff_eqOn_one (α : M) :
    Set.EqOn ((chartKernelCutoff (I := I) (M := M) α : C^∞⟮I, M; ℝ⟯) : M → ℝ) 1
      (tsupport
        (fun x : M => ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x)) := by
  intro x hx
  exact (chartKernelCutoff_eventually_one (I := I) (M := M) α).self_of_nhdsSet x hx

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem chartKernelCutoff_abs_le_one (α : M) (x : M) :
    |(chartKernelCutoff (I := I) (M := M) α : M → ℝ) x| ≤ 1 := by
  have h := chartKernelCutoff_mem_Icc (I := I) (M := M) α x
  rw [abs_le]
  exact ⟨le_trans (by norm_num) h.1, h.2⟩

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
lemma chartKernelCutoff_tsupport_subset_source (α : M) :
    tsupport ((chartKernelCutoff (I := I) (M := M) α : C^∞⟮I, M; ℝ⟯) : M → ℝ) ⊆
      (chartAt H α).source := by
  refine Subset.trans ?_ (cutoffKernelSet_subset_source (I := I) (M := M) α)
  refine closure_minimal ?_ (cutoffKernelSet_isClosed (I := I) (M := M) α)
  intro x hx
  rw [Function.mem_support] at hx
  by_contra hx_notin
  exact hx (chartKernelCutoff_zero_off_cutoffKernelSet (I := I) (M := M) α x hx_notin)

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem chartKernelCutoff_hasCompactSupport (α : M) :
    HasCompactSupport
      ((chartKernelCutoff (I := I) (M := M) α : C^∞⟮I, M; ℝ⟯) : M → ℝ) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (cutoffKernelSet_isCompact (I := I) (M := M) α) ?_
  intro x hx
  rw [Function.mem_support] at hx
  by_contra hx_notin
  exact hx (chartKernelCutoff_zero_off_cutoffKernelSet (I := I) (M := M) α x hx_notin)

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma chartKernelCutoff_tsupport_isCompact (α : M) :
    IsCompact
      (tsupport
        ((chartKernelCutoff (I := I) (M := M) α : C^∞⟮I, M; ℝ⟯) : M → ℝ)) :=
  chartKernelCutoff_hasCompactSupport (I := I) (M := M) α

def cutoffComponentScalar
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E)) :
    M → ℝ :=
  fun x : M => ((chartKernelCutoff (I := I) (M := M) α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x *
    tensorChartComponentRaw (I := I) (M := M) g r s S α Idx Jdx x

def cutoffComponentEuclid
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E)) :
    EuclN → ℝ :=
  chartPushedRaw (I := I) (M := M) α
    (cutoffComponentScalar (I := I) (M := M) g r s S α Idx Jdx)

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
lemma cutoffComponentScalar_tsupport_subset_source
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E)) :
    tsupport (cutoffComponentScalar (I := I) (M := M) g r s S α Idx Jdx) ⊆
      (chartAt H α).source := by
  refine Subset.trans ?_ (chartKernelCutoff_tsupport_subset_source (I := I) (M := M) α)
  unfold cutoffComponentScalar
  exact tsupport_smul_subset_left
    (f := fun x : M => ((chartKernelCutoff (I := I) (M := M) α : C^∞⟮I, M; ℝ⟯) :
      M → ℝ) x)
    (g := tensorChartComponentRaw (I := I) (M := M) g r s S α Idx Jdx)

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
lemma cutoffComponentScalar_hasCompactSupport
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E)) :
    HasCompactSupport (cutoffComponentScalar (I := I) (M := M) g r s S α Idx Jdx) := by
  exact (isClosed_tsupport _).isCompact

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
lemma cutoffComponentScalar_contMDiff
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E)) :
    ContMDiff I (𝓘(ℝ, ℝ)) ∞
      (cutoffComponentScalar (I := I) (M := M) g r s S α Idx Jdx) := by
  exact localizedTensorScalar_contMDiff g r s α (chartKernelCutoff (I := I) α).contMDiff
    (chartKernelCutoff_tsupport_subset_source (I := I) α) Idx Jdx S

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
lemma cutoffComponentScalar_measurable
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E)) :
    Measurable (cutoffComponentScalar (I := I) (M := M) g r s S α Idx Jdx) :=
  (cutoffComponentScalar_contMDiff g r s S α Idx Jdx).continuous.measurable

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
lemma cutoffComponentEuclid_eq_chartPushedRaw
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E)) :
    cutoffComponentEuclid (I := I) (M := M) g r s S α Idx Jdx =
      chartPushedRaw I α
        (cutoffComponentScalar (I := I) (M := M) g r s S α Idx Jdx) := rfl

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
lemma cutoffComponentEuclid_apply_of_mem
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    {y : EuclN} (hy : y ∈ chartTargetEuclid (I := I) (M := M) α) :
    cutoffComponentEuclid (I := I) (M := M) g r s S α Idx Jdx y =
      cutoffComponentScalar (I := I) (M := M) g r s S α Idx Jdx
        ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) := by
  rw [cutoffComponentEuclid_eq_chartPushedRaw]
  exact chartPushedRaw_apply_of_mem (I := I) (M := M) α _ hy

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
lemma cutoffComponentEuclid_apply_of_notMem
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    {y : EuclN} (hy : y ∉ chartTargetEuclid (I := I) (M := M) α) :
    cutoffComponentEuclid (I := I) (M := M) g r s S α Idx Jdx y = 0 := by
  rw [cutoffComponentEuclid_eq_chartPushedRaw]
  exact chartPushedRaw_apply_of_notMem (I := I) (M := M) α _ hy

omit [CompleteSpace E] [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
lemma sq_norm_le_const_mul_chartTensorInner_on_compact
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    {K_M : Set M} (hK_M_compact : IsCompact K_M)
    (hK_M_sub : K_M ⊆ (trivializationAt E (TangentSpace I) α).baseSet) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ b : M, b ∈ K_M → ∀ T : TensorRSModel r s ℝ E,
        ‖T‖ ^ 2 ≤ K * chartTensorInnerPointwiseRsModel
          (I := I) (M := M) g r s α b T T := by
  exact chartTrivializationNorm_le_const_mul_chartTensorInnerPointwise_rs_model_on_compact
    g r s α hK_M_compact hK_M_sub

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
alias chartTensorInner_tensorTrivProj_eq_tensorInner := _root_.DifferentialGeometry.Analysis.Parabolic.TensorSpectral.chartTensorInner_tensorTrivProj_eq_tensorInner_toFun

omit [CompleteSpace E] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
lemma cutoffComponentScalar_sq_le_const_mul_tensorInner
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (S : SmoothCcTensor g r s)
        (Idx : Fin r → Fin (Module.finrank ℝ E))
        (Jdx : Fin s → Fin (Module.finrank ℝ E))
        (b : M),
        (cutoffComponentScalar (I := I) (M := M)
            g r s S α Idx Jdx b) ^ 2 ≤
          C * tensorInnerPointwise (I := I) (M := M) g r s b
            (S.toFun b) (S.toFun b) := by
  have hKC_compact : IsCompact
      (tsupport ((chartKernelCutoff (I := I) (M := M) α : C^∞⟮I, M; ℝ⟯) :
        M → ℝ)) :=
    chartKernelCutoff_tsupport_isCompact (I := I) (M := M) α
  have hKC_sub : tsupport
      ((chartKernelCutoff (I := I) (M := M) α : C^∞⟮I, M; ℝ⟯) : M → ℝ) ⊆
      (trivializationAt E (TangentSpace I) α).baseSet := by
    rw [trivializationAt_baseSet_eq_chartAt_source]
    exact chartKernelCutoff_tsupport_subset_source (I := I) (M := M) α
  exact localized_tensorChartComponentRaw_sq_le g r s α hKC_compact hKC_sub
    (chartKernelCutoff (I := I) α) (fun _ hb => image_eq_zero_of_notMem_tsupport hb)
    (chartKernelCutoff_abs_le_one (I := I) α)

def cutoffChartKernel (α : M) : Set E :=
  (extChartAt I α) ''
    (tsupport
      ((chartKernelCutoff (I := I) (M := M) α : C^∞⟮I, M; ℝ⟯) : M → ℝ))

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
lemma cutoffChartKernel_isCompact (α : M) :
    IsCompact (cutoffChartKernel (I := I) (M := M) α) := by
  classical
  refine (chartKernelCutoff_tsupport_isCompact (I := I) (M := M) α).image_of_continuousOn ?_
  refine (continuousOn_extChartAt α).mono ?_
  intro x hx
  rw [extChartAt_source]
  exact chartKernelCutoff_tsupport_subset_source (I := I) (M := M) α hx

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
lemma cutoffChartKernel_subset_target (α : M) :
    cutoffChartKernel (I := I) (M := M) α ⊆ (extChartAt I α).target := by
  classical
  rintro y ⟨x, hx, rfl⟩
  have hx_source : x ∈ (extChartAt I α).source := by
    rw [extChartAt_source]
    exact chartKernelCutoff_tsupport_subset_source (I := I) (M := M) α hx
  exact (extChartAt I α).map_source hx_source

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
lemma cutoffComponentScalar_chartImage_subset_kernel
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E)) :
    (extChartAt I α) ''
        (tsupport (cutoffComponentScalar (I := I) (M := M)
          g r s S α Idx Jdx)) ⊆
      cutoffChartKernel (I := I) (M := M) α := by
  classical
  refine Set.image_mono ?_
  unfold cutoffComponentScalar
  exact tsupport_smul_subset_left
    (f := fun x : M => ((chartKernelCutoff (I := I) (M := M) α : C^∞⟮I, M; ℝ⟯) :
      M → ℝ) x)
    (g := tensorChartComponentRaw (I := I) (M := M) g r s S α Idx Jdx)

omit [CompleteSpace E] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
lemma cutoffComponentEuclid_eLpNorm_le_uniform
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (S : SmoothCcTensor g r s)
        (Idx : Fin r → Fin (Module.finrank ℝ E))
        (Jdx : Fin s → Fin (Module.finrank ℝ E)),
        eLpNorm (cutoffComponentEuclid (I := I) (M := M) g r s S α Idx Jdx) 2
            (chartLebesgueMeasure (I := I) (M := M) α) ≤
          ENNReal.ofReal C * ENNReal.ofReal ‖S‖ := by
  exact localizedTensorChartComponent_eLpNorm_le_uniform g r s α (chartKernelCutoff (I := I) α)
    (chartKernelCutoff_tsupport_subset_source (I := I) α)

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
lemma cutoffComponentEuclid_add
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S₁ S₂ : SmoothCcTensor g r s) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E)) :
    cutoffComponentEuclid (I := I) (M := M) g r s (S₁ + S₂) α Idx Jdx =
      (fun y => cutoffComponentEuclid (I := I) (M := M) g r s S₁ α Idx Jdx y +
        cutoffComponentEuclid (I := I) (M := M) g r s S₂ α Idx Jdx y) := by
  exact (localizedTensorChartComponent g r s α (chartKernelCutoff (I := I) α)
    Idx Jdx).map_add S₁ S₂

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
lemma cutoffComponentEuclid_smul
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (c : ℝ) (S : SmoothCcTensor g r s) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E)) :
    cutoffComponentEuclid (I := I) (M := M) g r s (c • S) α Idx Jdx =
      (fun y => c • cutoffComponentEuclid (I := I) (M := M)
        g r s S α Idx Jdx y) := by
  exact (localizedTensorChartComponent g r s α (chartKernelCutoff (I := I) α)
    Idx Jdx).map_smul c S

def tensorL2ChartComponentCutoff
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (u : TensorL2 r s g) (α : M)
    (P₀ : TensorCompIdx (E := E) r s) :
    Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α) :=
  localizedTensorL2ChartComponentCLM g r s α (chartKernelCutoff (I := I) α)
    (chartKernelCutoff_tsupport_subset_source (I := I) α) P₀ u

def tensorL2ChartComponentCutoffCLM
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (P₀ : TensorCompIdx (E := E) r s) :
    TensorL2 r s g →L[ℝ] Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α) :=
  localizedTensorL2ChartComponentCLM g r s α (chartKernelCutoff (I := I) α)
    (chartKernelCutoff_tsupport_subset_source (I := I) α) P₀

omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
@[simp] lemma tensorL2ChartComponentCutoffCLM_apply
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (P₀ : TensorCompIdx (E := E) r s)
    (u : TensorL2 r s g) :
    tensorL2ChartComponentCutoffCLM (I := I) (M := M) g r s α P₀ u =
      tensorL2ChartComponentCutoff (I := I) (M := M) g r s u α P₀ := rfl

omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
lemma tensorL2ChartComponentCutoff_smoothToTensorL2_coeFn
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) (α : M)
    (P₀ : TensorCompIdx (E := E) r s) :
    ((tensorL2ChartComponentCutoff (I := I) (M := M) g r s
        (S : TensorL2 r s g) α P₀ :
        Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) =ᵐ[
        chartLebesgueMeasure (I := I) (M := M) α]
      cutoffComponentEuclid (I := I) (M := M) g r s S α P₀.1 P₀.2 := by
  have h := localizedTensorL2ChartComponentCLM_coe g r s α (chartKernelCutoff (I := I) α)
    (chartKernelCutoff_tsupport_subset_source (I := I) α) P₀ S
  exact (Filter.EventuallyEq.of_eq (congrArg (fun u : Lp ℝ 2 (chartLebesgueMeasure (I := I) α) =>
    (u : EuclN → ℝ)) h)).trans (MemLp.coeFn_toLp _)

omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] in
theorem tensorL2Inner_cutoff_chartKernelSupported_pull
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (u : TensorL2 r s g) (Sg : SmoothCcTensor g r s)
    (hSg : tsupport Sg.toFun ⊆
      tsupport ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ)) :
    (⟪u, (Sg : TensorL2 r s g)⟫_ℝ : ℝ) =
      ∫ y in chartTargetEuclid (I := I) (M := M) α,
        densityOnEuclid (I := I) g α y *
          (∑ P : CompIdx E r s, ∑ Q : CompIdx E r s,
            covChartMetricGram (I := I) (M := M) g r s α P Q y *
              ((tensorL2ChartComponentCutoff (I := I) (M := M) g r s u α P :
                  Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) y *
              tensorComponentEuclid (I := I) (M := M) g r s Sg α Q y)
        ∂(volume : Measure EuclN) := by
  classical
  have hsrc := hSg.trans (chartAtlasPOU_isSubordinate I M α)
  let χ := chartKernelCutoff (I := I) α
  have hχ : ∀ P : CompIdx E r s, tensorComponentEuclid g r s Sg α P =
      localizedTensorChartComponent g r s α χ P.1 P.2 Sg := by
    intro P
    apply congrArg (chartPushedRaw I α)
    funext b
    let v := tensorChartComponentRaw g r s Sg α P.1 P.2
    change v b = χ b * v b
    by_cases hb : b ∈ tsupport Sg.toFun
    · have he : χ b = 1 := chartKernelCutoff_eqOn_one (I := I) α (hSg hb)
      rw [he, one_mul]
    · have hz : v b = 0 := image_eq_zero_of_notMem_tsupport
        (fun h => hb (tensorChartComponentRaw_tsupport_subset g r s Sg α P.1 P.2 h))
      rw [hz, mul_zero]
  rw [real_inner_comm, tensorL2Inner_localized_chart_pull g r s α χ
    (chartKernelCutoff_tsupport_subset_source (I := I) α) u Sg Sg hsrc hsrc hχ]
  apply integral_congr_ae
  refine .of_forall fun y => ?_
  apply congrArg (densityOnEuclid (I := I) g α y * ·)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun P _ => Finset.sum_congr rfl fun Q _ => ?_
  rw [covChartMetricGram_symm g r s α Q P y, mul_right_comm]
  rfl

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry

end
