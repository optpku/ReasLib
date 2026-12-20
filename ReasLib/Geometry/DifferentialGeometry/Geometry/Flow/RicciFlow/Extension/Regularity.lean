/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Metric.Family.ChartCurvature.TensorContinuity
import ReasLib.Geometry.DifferentialGeometry.Geometry.Metric.Family.ChartCurvature.WithinSmoothnessScalar
import ReasLib.Geometry.DifferentialGeometry.Geometry.Metric.Family.ConnectionRegularity
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.ConjugatingFlow.Properties
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.GaugeRecovery.RicciContinuityInMetricTime
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Basic
import ReasLib.Geometry.DifferentialGeometry.Geometry.Curvature.Metric.LeviCivita
import ReasLib.Geometry.DifferentialGeometry.Geometry.Metric.Family.Continuity
import ReasLib.Geometry.DifferentialGeometry.Analysis.Calculus.TimeJet.Commutation
import Mathlib.Analysis.Calculus.ContDiff.Comp
import ReasLib.Geometry.DifferentialGeometry.Geometry.Connection.ChartBridge.Connection.ChristoffelDerivative
open DifferentialGeometry.Tensor.RicciIdentity
open DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Operator

set_option autoImplicit false

namespace DifferentialGeometry.PDE.RicciFlow

open Bundle
open scoped Manifold ContDiff

open DifferentialGeometry.Integral
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Spectral.DeTurckCoefficients

variable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [BoundarylessManifold I M]
      [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

omit [CompactSpace M] [BoundarylessManifold I M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem metricCLMSection_jointContMDiffOn_of_chartGram_Ioo
    (g : ℝ → SmoothRiemannianMetric I M) (a b : ℝ)
    (hgram : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞
        (fun p : ℝ × M =>
          DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (g p.1) x₀ p.2 i j)
        (Set.Ioo a b ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet)) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I)
      (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M => (TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y => TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) q.2
        ((g q.1).inner q.2)))
      (Set.Ioo a b ×ˢ Set.univ) := by
  exact metricCLMSection_jointContMDiffOn_of_chartGram_on g (Set.Ioo a b) hgram

omit [CompactSpace M]
  [NeZero (Module.finrank ℝ E)]
  [BoundarylessManifold I M]
  [I.Boundaryless]
  [T2Space M]
  [SigmaCompactSpace M] in
theorem chartGramOnE_jointContDiffOn
    (g : ℝ → SmoothRiemannianMetric I M) (a b : ℝ) (α : M)
    (hsmooth : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞
        (fun p : ℝ × M =>
          DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (g p.1) x₀ p.2 i j)
        (Set.Ioo a b ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))
    (i j : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞
      (fun p : ℝ × E =>
        DifferentialGeometry.Geometry.Operator.chartGramOnE (I := I) (g p.1) α i j p.2)
      (Set.Ioo a b ×ˢ interior ((extChartAt I α).target)) :=
  chartGramOnE_set (I := I) g (Set.Ioo a b) α hsmooth i j

omit [CompactSpace M]
  [NeZero (Module.finrank ℝ E)]
  [BoundarylessManifold I M]
  [I.Boundaryless]
  [T2Space M]
  [SigmaCompactSpace M] in
@[deprecated_arg hJ _hJ (since := "2026-12-15"),
  deprecated_arg hk _hk (since := "2026-12-15")]
theorem chartGram_jet_set
    (g : ℝ → SmoothRiemannianMetric I M) (J : Set ℝ) (_hJ : UniqueDiffOn ℝ J) (α : M)
    (hsmooth : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞
        (fun p : ℝ × M =>
          DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (g p.1) x₀ p.2 i j)
        (J ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))
    {Sp : Set (ℝ × M)}
    (hSp : Sp ⊆ J ×ˢ chartLeviCivitaGoodSet (I := I) α)
    (k : ℕ) (_hk : k ≤ 2) (i j : Fin (Module.finrank ℝ E)) :
    ContinuousOn
      (fun q : ℝ × M =>
        iteratedFDeriv ℝ k
          (DifferentialGeometry.Geometry.Operator.chartGramOnE (I := I) (g q.1) α i j)
          (extChartAt I α q.2)) Sp := by
  have hF := chartGramOnE_set (I := I) g J α hsmooth i j
  exact (contMDiffOn_iteratedFDeriv_comp_prod_extChartAt hF hSp k).continuousOn

omit [CompactSpace M]
  [NeZero (Module.finrank ℝ E)]
  [BoundarylessManifold I M]
  [I.Boundaryless]
  [T2Space M]
  [SigmaCompactSpace M] in
theorem chartGram_iteratedFDeriv_jointContinuousOn_of_contMDiffOn
    (g : ℝ → SmoothRiemannianMetric I M) (a b : ℝ) (α : M)
    (hsmooth : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞
        (fun p : ℝ × M =>
          DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (g p.1) x₀ p.2 i j)
        (Set.Ioo a b ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))
    {Sp : Set (ℝ × M)}
    (hSp : Sp ⊆ Set.Ioo a b ×ˢ chartLeviCivitaGoodSet (I := I) α)
    (k : ℕ) (i j : Fin (Module.finrank ℝ E)) :
    ContinuousOn
      (fun q : ℝ × M =>
        iteratedFDeriv ℝ k
          (DifferentialGeometry.Geometry.Operator.chartGramOnE (I := I) (g q.1) α i j)
          (extChartAt I α q.2)) Sp := by
  have hF := chartGramOnE_jointContDiffOn (I := I) g a b α hsmooth i j
  exact (contMDiffOn_iteratedFDeriv_comp_prod_extChartAt hF hSp k).continuousOn

omit [CompactSpace M] [BoundarylessManifold I M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem metricFrameComp_jointContMDiffOn_of_chartGram
    (g : ℝ → SmoothRiemannianMetric I M) (a b : ℝ)
    (hsmooth : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞
        (fun p : ℝ × M =>
          DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (g p.1) x₀ p.2 i j)
        (Set.Ioo a b ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))
    {Idx : Type} (frame : Idx → (x : M) → TangentSpace I x) {u : Set M}
    (hframe : IsLocalFrameOn I E (∞ : WithTop ℕ∞) frame u) (i j : Idx) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => (g p.1).inner p.2 (frame i p.2) (frame j p.2))
      (Set.Ioo a b ×ˢ u) := by
  exact metric_frame_contMDiffOn (Set.Ioo a b) g
    (metricCLMSection_jointContMDiffOn_of_chartGram_Ioo g a b hsmooth) frame hframe i j

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem metricVariationEquationOn_of_pde
    (g : ℝ → SmoothRiemannianMetric I M) {a b : ℝ} (hab : a < b)
    (hpde : ∀ t ∈ Set.Ico a b, ∀ (x : M) (v w : TangentSpace I x),
      HasDerivWithinAt (fun s : ℝ => (g s).inner x v w)
        ((-2 : ℝ) * DifferentialGeometry.Geometry.Curvature.ricciTensor (I := I) (g t) x v w)
        (Set.Ici a) t) :
    MetricVariationEquationOn (I := I)
      ({ base := { metric := g } } :
        SolutionOn (I := I) (M := M) (RealTimeInterval.closedOpen a b hab)) := by
  intro t x X Y
  have ht : (t : ℝ) ∈ Set.Ioo a b := t.2
  have htmem : (t : ℝ) ∈ Set.Ico a b := Set.Ioo_subset_Ico_self ht
  have h : HasDerivWithinAt (fun s : ℝ => (g s).inner x X Y)
      ((-2 : ℝ) * DifferentialGeometry.Geometry.Curvature.ricciTensor (I := I) (g (t : ℝ)) x X Y)
      (Set.Ico a b) (t : ℝ) :=
    (hpde (t : ℝ) htmem x X Y).mono Set.Ico_subset_Ici_self
  simpa [MetricVariationEquationOn,
    DifferentialGeometry.PDE.RicciFlow.MetricConnectionFamilyVariationEquationOn,
    SolutionOn.family, RicciAtFamily.toTensorField, SolutionOn.ricciAt,
    SolutionFamily.ricciAt,
    DifferentialGeometry.Geometry.Curvature.RealTimeInterval.closedOpen,
    metricRicciAt_apply_eq_ricciTensor] using h

omit [CompactSpace M] [BoundarylessManifold I M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [T2Space M] [SigmaCompactSpace M] in
theorem metricFamilySmoothOn_of_chartGram
    (g : ℝ → SmoothRiemannianMetric I M) {a b : ℝ} (hab : a < b)
    (hsmooth : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞
        (fun p : ℝ × M =>
          DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (g p.1) x₀ p.2 i j)
        (Set.Ioo a b ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))
    (hcont : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
      ContinuousOn
        (fun p : ℝ × M =>
          DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (g p.1) x₀ p.2 i j)
        (Set.Ico a b ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet)) :
    DifferentialGeometry.Geometry.Curvature.MetricFamilySmoothOn (I := I) (M := M)
      (RealTimeInterval.closedOpen a b hab)
      ({ base := { metric := g } } :
        SolutionOn (I := I) (M := M) (RealTimeInterval.closedOpen a b hab)).family.metric := by
  exact (metricFamilySmoothOn_iff_chartGram (RealTimeInterval.closedOpen a b hab) g).mpr
    ⟨hsmooth, hcont⟩

omit [CompactSpace M] in
omit [I.Boundaryless]
  [NeZero (Module.finrank ℝ E)]
  [SigmaCompactSpace M] in
omit [BoundarylessManifold I M] in
@[deprecated_arg hJ _hJ (since := "2026-12-15")]
theorem ricciCont_of_joint [I.Boundaryless]
    (g : ℝ → SmoothRiemannianMetric I M) (J : Set ℝ) (_hJ : UniqueDiffOn ℝ J)
    (hsmooth : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞
        (fun p : ℝ × M =>
          DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (g p.1) x₀ p.2 i j)
        (J ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet)) :
    DifferentialGeometry.Geometry.Curvature.tensor0SFamilyContinuousOnSet (I := I) (M := M) 2
      J (fun t x => metricRicciAt (I := I) (g t) x) := by
  refine metricRicciAt_continuous_of_chart g (chartLeviCivitaGoodSet (I := I))
    (fun a => (chartLeviCivitaGoodSet_isOpen (I := I) a).mem_nhds (self_mem_chartLeviCivitaGoodSet a))
    (fun _ => Set.Subset.refl _) ?_
  intro a i j
  refine (contMDiffOn_comp_prod_extChartAt (I := I) (α := a)
    (f := fun z : ℝ × E => chartRicciTensor (g z.1) a i j z.2) ?_ (Set.Subset.refl _)).continuousOn
  intro p hp
  exact (ChartGramSmoothWithinAt.of_contDiffOn (g := g) (α := a) (p := p)
    (chartGramOnE_set g J a hsmooth) hp).ricci i j

omit [CompactSpace M] in
omit [I.Boundaryless]
  [NeZero (Module.finrank ℝ E)]
  [SigmaCompactSpace M] in
omit [BoundarylessManifold I M] in
theorem ricciCont_interior_of_chartGram [I.Boundaryless]
    (g : ℝ → SmoothRiemannianMetric I M) (a b : ℝ)
    (hsmooth : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞
        (fun p : ℝ × M =>
          DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (g p.1) x₀ p.2 i j)
        (Set.Ioo a b ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet)) :
    DifferentialGeometry.Geometry.Curvature.tensor0SFamilyContinuousOnSet (I := I) (M := M) 2
      (Set.Ioo a b) (fun t x => metricRicciAt (I := I) (g t) x) :=
  ricciCont_of_joint (I := I) g (Set.Ioo a b) isOpen_Ioo.uniqueDiffOn hsmooth

omit [CompactSpace M] in
omit [I.Boundaryless]
  [NeZero (Module.finrank ℝ E)]
  [SigmaCompactSpace M] in
omit [BoundarylessManifold I M] in
@[deprecated_arg hJ _hJ (since := "2026-12-15")]
theorem rm04Cont_of_joint [I.Boundaryless]
    (g : ℝ → SmoothRiemannianMetric I M) (J : Set ℝ) (_hJ : UniqueDiffOn ℝ J)
    (hsmooth : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞
        (fun p : ℝ × M =>
          DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (g p.1) x₀ p.2 i j)
        (J ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet)) :
    DifferentialGeometry.Geometry.Curvature.tensor0SFamilyContinuousOnSet (I := I) (M := M) 4
      J
      (fun t x => DifferentialGeometry.Geometry.Curvature.metricRm04At (I := I) (g t) x) := by
  refine metricRm04At_continuous_of_chart g (chartLeviCivitaGoodSet (I := I))
    (fun a => (chartLeviCivitaGoodSet_isOpen (I := I) a).mem_nhds (self_mem_chartLeviCivitaGoodSet a))
    (fun _ => Set.Subset.refl _) ?_ ?_
  · intro a i j k l
    refine (contMDiffOn_comp_prod_extChartAt (I := I) (α := a)
      (f := fun z : ℝ × E => chartRiemannTensor (g z.1) a i j k l z.2) ?_ (Set.Subset.refl _)).continuousOn
    intro p hp
    exact (ChartGramSmoothWithinAt.of_contDiffOn (g := g) (α := a) (p := p)
      (chartGramOnE_set g J a hsmooth) hp).riemann i j k l
  · exact fun a i j => (hsmooth a i j).continuousOn.mono
      (fun _ hq => ⟨hq.1, chartLeviCivitaGoodSet_mem_baseSet (I := I) hq.2⟩)

omit [CompactSpace M] in
omit [I.Boundaryless]
  [NeZero (Module.finrank ℝ E)]
  [SigmaCompactSpace M] in
omit [BoundarylessManifold I M] in
theorem rm04Cont_interior_of_chartGram [I.Boundaryless]
    (g : ℝ → SmoothRiemannianMetric I M) (a b : ℝ)
    (hsmooth : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞
        (fun p : ℝ × M =>
          DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (g p.1) x₀ p.2 i j)
        (Set.Ioo a b ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet)) :
    DifferentialGeometry.Geometry.Curvature.tensor0SFamilyContinuousOnSet (I := I) (M := M) 4
      (Set.Ioo a b)
      (fun t x => DifferentialGeometry.Geometry.Curvature.metricRm04At (I := I) (g t) x) :=
  rm04Cont_of_joint (I := I) g (Set.Ioo a b) isOpen_Ioo.uniqueDiffOn hsmooth

omit [CompactSpace M] in
omit [I.Boundaryless]
  [NeZero (Module.finrank ℝ E)]
  [SigmaCompactSpace M] in
omit [BoundarylessManifold I M] in
@[deprecated_arg hJ _hJ (since := "2026-12-15")]
theorem scalarCont_of_joint [I.Boundaryless]
    (g : ℝ → SmoothRiemannianMetric I M) (J : Set ℝ) (_hJ : UniqueDiffOn ℝ J)
    (hsmooth : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞
        (fun p : ℝ × M =>
          DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (g p.1) x₀ p.2 i j)
        (J ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet)) :
    ContinuousOn (fun q : ℝ × M => metricScalarAt (I := I) (g q.1) q.2)
      (J ×ˢ (Set.univ : Set M)) := by
  exact (metricScalarAt_joint_contMDiffOn_of_chartGram g hsmooth).continuousOn

omit [CompactSpace M] in
omit [I.Boundaryless]
  [NeZero (Module.finrank ℝ E)]
  [SigmaCompactSpace M] in
omit [BoundarylessManifold I M] in
theorem scalarCont_interior_of_chartGram [I.Boundaryless]
    (g : ℝ → SmoothRiemannianMetric I M) (a b : ℝ)
    (hsmooth : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞
        (fun p : ℝ × M =>
          DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (g p.1) x₀ p.2 i j)
        (Set.Ioo a b ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet)) :
    ContinuousOn (fun q : ℝ × M => metricScalarAt (I := I) (g q.1) q.2)
      (Set.Ioo a b ×ˢ (Set.univ : Set M)) :=
  scalarCont_of_joint (I := I) g (Set.Ioo a b) isOpen_Ioo.uniqueDiffOn hsmooth

omit [CompactSpace M] [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
omit [BoundarylessManifold I M] in
@[deprecated_arg hJ _hJ (since := "2026-12-15")]
theorem scalarTime_of_joint [I.Boundaryless]
    (g : ℝ → SmoothRiemannianMetric I M) (J : Set ℝ) (_hJ : UniqueDiffOn ℝ J)
    (hsmooth : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞
        (fun p : ℝ × M =>
          DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (g p.1) x₀ p.2 i j)
        (J ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))
    (t : ℝ) (ht : t ∈ J) (x : M) :
    DifferentiableWithinAt ℝ (fun s : ℝ => metricScalarAt (I := I) (g s) x) J t := by
  have h := metricScalarAt_joint_contMDiffOn_of_chartGram g hsmooth
  have hc : ContMDiffOn 𝓘(ℝ) (𝓘(ℝ).prod I) ∞ (fun s : ℝ => (s, x)) J :=
    contMDiffOn_id.prodMk contMDiffOn_const
  exact ((h.comp hc fun _ hs => ⟨hs, Set.mem_univ _⟩).contDiffOn.differentiableOn
    (by simp)) t ht

omit [CompactSpace M] [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
omit [BoundarylessManifold I M] in
theorem scalarTime_interior_of_chartGram [I.Boundaryless]
    (g : ℝ → SmoothRiemannianMetric I M) (a b : ℝ)
    (hsmooth : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞
        (fun p : ℝ × M =>
          DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (g p.1) x₀ p.2 i j)
        (Set.Ioo a b ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))
    (t : ℝ) (ht : t ∈ Set.Ioo a b) (x : M) :
    DifferentiableWithinAt ℝ (fun s : ℝ => metricScalarAt (I := I) (g s) x) (Set.Ioo a b) t :=
  scalarTime_of_joint (I := I) g (Set.Ioo a b) isOpen_Ioo.uniqueDiffOn hsmooth t ht x

omit [I.Boundaryless] in
omit [CompactSpace M] [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem solutionOn_of_joint [I.Boundaryless]
    {a b : ℝ} (hab : a < b) (g : ℝ → SmoothRiemannianMetric I M)
    (hjoint : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞
        (fun p : ℝ × M =>
          DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (g p.1) x₀ p.2 i j)
        (Set.Ico a b ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))
    (hpde : ∀ t ∈ Set.Ico a b, ∀ (x : M) (v w : TangentSpace I x),
      HasDerivWithinAt (fun s : ℝ => (g s).inner x v w)
        ((-2 : ℝ) * DifferentialGeometry.Geometry.Curvature.ricciTensor (I := I) (g t) x v w)
        (Set.Ici a) t) :
    IsSolutionOn (I := I)
      ({ base := { metric := g } } :
        SolutionOn (I := I) (M := M) (RealTimeInterval.closedOpen a b hab)) := by
  have hsmooth : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞
        (fun p : ℝ × M =>
          DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (g p.1) x₀ p.2 i j)
        (Set.Ioo a b ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet) :=
    fun x₀ i j => (hjoint x₀ i j).mono (Set.prod_mono_left Set.Ioo_subset_Ico_self)
  have hcont : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
      ContinuousOn
        (fun p : ℝ × M =>
          DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (g p.1) x₀ p.2 i j)
        (Set.Ico a b ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet) :=
    fun x₀ i j => (hjoint x₀ i j).continuousOn
  refine
    { smoothMetric := metricFamilySmoothOn_of_chartGram (I := I) g hab hsmooth hcont
      smoothConnection := ?_
      equation := metricVariationEquationOn_of_pde (I := I) g hab hpde
      scalarCont := ?_
      scalarTime := ?_
      ricciCont := ?_
      rm04Cont := ?_
      ricciNormSpace := ?_
      ricciNormGrad := ?_ }
  · intro t
    simpa [SolutionOn.family, SolutionFamily.connection,
      DifferentialGeometry.Geometry.Curvature.MetricConnectionFamilyOn.connectionAt]
      using leviCivitaConnectionOfMetric_contMDiffCovariantDerivative (I := I) (g (t : ℝ))
  · exact (scalarCont_of_joint (I := I) g (Set.Ico a b) (uniqueDiffOn_Ico a b) hjoint).congr
      (fun _ _ => rfl)
  · intro K t ht hK x
    simpa [SolutionOn.scalar, SolutionFamily.scalar] using
      (scalarTime_of_joint (I := I) g (Set.Ico a b) (uniqueDiffOn_Ico a b) hjoint t
        (hK ht) x).mono hK
  · refine DifferentialGeometry.Geometry.Curvature.tensor0SFamilyContinuousOnSet.congr
      (ricciCont_of_joint (I := I) g (Set.Ico a b) (uniqueDiffOn_Ico a b) hjoint)
      (fun t _ x => ?_)
    simp only [SolutionOn.ricci, SolutionFamily.ricci_apply, SolutionFamily.ricciAt]
  · refine DifferentialGeometry.Geometry.Curvature.tensor0SFamilyContinuousOnSet.congr
      (rm04Cont_of_joint (I := I) g (Set.Ico a b) (uniqueDiffOn_Ico a b) hjoint)
      (fun t _ x => ?_)
    simp only [SolutionFamily.rm04, metricRm04_apply]
  · intro t ht x
    have h := (DifferentialGeometry.Tensor.RSTensor.normSq02_smooth (I := I) (M := M)
      (g (t : ℝ)) (metricRicci (I := I) (M := M) (g (t : ℝ)))).mdifferentiableAt
      (by simp) (x := x)
    refine h.congr_of_eventuallyEq ?_
    filter_upwards with y
    simp only [ricciNorm, SolutionOn.ricci, SolutionOn.family,
      SolutionFamily.ricci_apply, SolutionFamily.ricciAt, metricRicci_apply]
  · intro t ht x
    have hs : ContMDiff I 𝓘(ℝ, ℝ) ∞
        (ricciNorm (I := I)
          ({ base := { metric := g } } : SolutionOn (I := I) (M := M)
            (RealTimeInterval.closedOpen a b hab)) (t : ℝ)) := by
      refine (DifferentialGeometry.Tensor.RSTensor.normSq02_smooth (I := I) (M := M)
        (g (t : ℝ)) (metricRicci (I := I) (M := M) (g (t : ℝ)))).congr ?_
      intro y
      simp only [ricciNorm, SolutionOn.ricci, SolutionOn.family,
        SolutionFamily.ricci_apply, SolutionFamily.ricciAt, metricRicci_apply]
    exact gradientFun_mdiffAt (I := I) (g (t : ℝ)) hs x

omit [CompactSpace M] [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem isSolutionOn_of_metric_extension
    {α omega b : ℝ} (hαb : α < b) (hαω : α < omega)
    (g_ext : ℝ → SmoothRiemannianMetric I M)
    (S : SolutionOn (I := I) (M := M) (RealTimeInterval.closedOpen α omega hαω))
    (hS : IsSolutionOn (I := I) S)
    (hagree : ∀ s : ℝ, s < omega → g_ext s = S.base.metric s)
    (hsmooth : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞
        (fun p : ℝ × M =>
          DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (g_ext p.1) x₀ p.2 i j)
        (Set.Ioo α b ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))
    (hcont : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
      ContinuousOn
        (fun p : ℝ × M =>
          DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (g_ext p.1) x₀ p.2 i j)
        (Set.Ico α b ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))
    (hpde : ∀ t ∈ Set.Ico α b, ∀ (x : M) (v w : TangentSpace I x),
      HasDerivWithinAt (fun s : ℝ => (g_ext s).inner x v w)
        ((-2 : ℝ) * DifferentialGeometry.Geometry.Curvature.ricciTensor (I := I) (g_ext t) x v w)
        (Set.Ici α) t) :
    IsSolutionOn (I := I)
      ({ base := { metric := g_ext } } :
        SolutionOn (I := I) (M := M) (RealTimeInterval.closedOpen α b hαb)) := by
  refine
    { smoothMetric := ?_
      smoothConnection := ?_
      equation := ?_
      scalarCont := ?_
      scalarTime := ?_
      ricciCont := ?_
      rm04Cont := ?_
      ricciNormSpace := ?_
      ricciNormGrad := ?_ }
  · exact metricFamilySmoothOn_of_chartGram (I := I) g_ext hαb hsmooth hcont
  · intro t
    simpa [SolutionOn.family, SolutionFamily.connection,
      DifferentialGeometry.Geometry.Curvature.MetricConnectionFamilyOn.connectionAt]
      using leviCivitaConnectionOfMetric_contMDiffCovariantDerivative (I := I) (g_ext (t : ℝ))
  · exact metricVariationEquationOn_of_pde (I := I) g_ext hαb hpde
  · have hinterior : ContinuousOn (fun q : ℝ × M => metricScalarAt (I := I) (g_ext q.1) q.2)
        (Set.Ioo α b ×ˢ (Set.univ : Set M)) :=
      scalarCont_interior_of_chartGram (I := I) g_ext α b hsmooth
    have hhalf : ContinuousOn (fun q : ℝ × M => metricScalarAt (I := I) (g_ext q.1) q.2)
        (Set.Ico α omega ×ˢ (Set.univ : Set M)) := by
      refine hS.scalarCont.congr (fun q hq => ?_)
      simp only [SolutionOn.scalar, SolutionFamily.scalar, hagree q.1 hq.1.2]
    have hglue : ContinuousOn (fun q : ℝ × M => metricScalarAt (I := I) (g_ext q.1) q.2)
        (Set.Ico α b ×ˢ (Set.univ : Set M)) := by
      intro p hp
      rcases lt_or_ge p.1 omega with hlt | hge
      · have hU : {q : ℝ × M | q.1 < omega} ∈ nhds p :=
          (isOpen_lt continuous_fst continuous_const).mem_nhds hlt
        refine (continuousWithinAt_inter hU).mp ((hhalf.mono ?_).continuousWithinAt ⟨hp, hlt⟩)
        rintro ⟨t, x⟩ ⟨ht, htω⟩
        exact ⟨⟨ht.1.1, htω⟩, Set.mem_univ x⟩
      · have hU : {q : ℝ × M | α < q.1} ∈ nhds p :=
          (isOpen_lt continuous_const continuous_fst).mem_nhds (lt_of_lt_of_le hαω hge)
        refine (continuousWithinAt_inter hU).mp ((hinterior.mono ?_).continuousWithinAt
          ⟨hp, lt_of_lt_of_le hαω hge⟩)
        rintro ⟨t, x⟩ ⟨ht, hαt⟩
        exact ⟨⟨hαt, ht.1.2⟩, Set.mem_univ x⟩
    exact hglue.congr (fun q _ => rfl)
  · intro K t htK hKsub x
    have hmain : DifferentiableWithinAt ℝ (fun s : ℝ => metricScalarAt (I := I) (g_ext s) x)
        (Set.Ico α b) t := by
      rcases (hKsub htK).1.eq_or_lt with hα | hα
      · have hgerm : Set.Ico α omega =ᶠ[nhds t] Set.Ico α b := by
          have h1 : Set.Iio omega ∈ nhds t := Iio_mem_nhds (hα ▸ hαω)
          have h2 : Set.Iio b ∈ nhds t := Iio_mem_nhds (hα ▸ hαb)
          filter_upwards [h1, h2] with s hs1 hs2
          simp only [Set.mem_Iio] at hs1 hs2
          exact propext ⟨fun h => ⟨h.1, hs2⟩, fun h => ⟨h.1, hs1⟩⟩
        refine (differentiableWithinAt_congr_set hgerm).mp ?_
        refine (hS.scalarTime (K := Set.Ico α omega) (t := t) ⟨hα.le, hα ▸ hαω⟩
          subset_rfl x).congr (fun s hs => ?_) ?_
        · simp only [SolutionOn.scalar, SolutionFamily.scalar, hagree s hs.2]
        · simp only [SolutionOn.scalar, SolutionFamily.scalar, hagree t (hα ▸ hαω)]
      · have hgerm : Set.Ioo α b =ᶠ[nhds t] Set.Ico α b := by
          filter_upwards [Ioi_mem_nhds hα] with s hs1
          simp only [Set.mem_Ioi] at hs1
          exact propext ⟨fun h => ⟨h.1.le, h.2⟩, fun h => ⟨hs1, h.2⟩⟩
        refine (differentiableWithinAt_congr_set hgerm).mp ?_
        exact scalarTime_interior_of_chartGram (I := I) g_ext α b hsmooth t
          ⟨hα, (hKsub htK).2⟩ x
    exact hmain.mono hKsub
  · have hinterior :
        DifferentialGeometry.Geometry.Curvature.tensor0SFamilyContinuousOnSet (I := I) (M := M) 2
          (Set.Ioo α b) (fun t x => metricRicciAt (I := I) (g_ext t) x) :=
      ricciCont_interior_of_chartGram (I := I) g_ext α b hsmooth
    have hhalf :
        DifferentialGeometry.Geometry.Curvature.tensor0SFamilyContinuousOnSet (I := I) (M := M) 2
          (Set.Ico α omega) (fun t x => metricRicciAt (I := I) (g_ext t) x) := by
      refine DifferentialGeometry.Geometry.Curvature.tensor0SFamilyContinuousOnSet.congr
        hS.ricciCont (fun t ht x => ?_)
      have h : g_ext t = S.base.metric t := hagree t ht.2
      simp only [SolutionOn.ricci, SolutionFamily.ricci_apply, SolutionFamily.ricciAt, h]
    have hglued :=
      DifferentialGeometry.Geometry.Curvature.tensor0SFamilyContinuousOnSet.of_union_closedOpen
        (I := I) (M := M) (a := α) (c := omega) (b := b) hαω hhalf hinterior
    refine DifferentialGeometry.Geometry.Curvature.tensor0SFamilyContinuousOnSet.congr
      hglued (fun t _ x => ?_)
    simp only [SolutionOn.ricci, SolutionFamily.ricci_apply, SolutionFamily.ricciAt]
  · have hinterior :
        DifferentialGeometry.Geometry.Curvature.tensor0SFamilyContinuousOnSet (I := I) (M := M) 4
          (Set.Ioo α b)
          (fun t x => DifferentialGeometry.Geometry.Curvature.metricRm04At (I := I) (g_ext t) x) :=
      rm04Cont_interior_of_chartGram (I := I) g_ext α b hsmooth
    have hhalf :
        DifferentialGeometry.Geometry.Curvature.tensor0SFamilyContinuousOnSet (I := I) (M := M) 4
          (Set.Ico α omega)
          (fun t x => DifferentialGeometry.Geometry.Curvature.metricRm04At (I := I) (g_ext t)
            x) := by
      refine DifferentialGeometry.Geometry.Curvature.tensor0SFamilyContinuousOnSet.congr
        hS.rm04Cont (fun t ht x => ?_)
      have h : g_ext t = S.base.metric t := hagree t ht.2
      simp only [SolutionFamily.rm04, metricRm04_apply, h]
    have hglued :=
      DifferentialGeometry.Geometry.Curvature.tensor0SFamilyContinuousOnSet.of_union_closedOpen
        (I := I) (M := M) (a := α) (c := omega) (b := b) hαω hhalf hinterior
    refine DifferentialGeometry.Geometry.Curvature.tensor0SFamilyContinuousOnSet.congr
      hglued (fun t _ x => ?_)
    simp only [SolutionFamily.rm04, metricRm04_apply]
  · intro t ht x
    have h := (DifferentialGeometry.Tensor.RSTensor.normSq02_smooth (I := I) (M := M)
      (g_ext (t : ℝ)) (metricRicci (I := I) (M := M) (g_ext (t : ℝ)))).mdifferentiableAt
      (by simp) (x := x)
    refine h.congr_of_eventuallyEq ?_
    filter_upwards with y
    simp only [ricciNorm, SolutionOn.ricci, SolutionOn.family,
      SolutionFamily.ricci_apply, SolutionFamily.ricciAt, metricRicci_apply]
  · intro t ht x
    have hsmooth : ContMDiff I 𝓘(ℝ, ℝ) ∞
        (ricciNorm (I := I)
          ({ base := { metric := g_ext } } : SolutionOn (I := I) (M := M)
            (RealTimeInterval.closedOpen α b hαb)) (t : ℝ)) := by
      refine (DifferentialGeometry.Tensor.RSTensor.normSq02_smooth (I := I) (M := M)
        (g_ext (t : ℝ)) (metricRicci (I := I) (M := M) (g_ext (t : ℝ)))).congr ?_
      intro y
      simp only [ricciNorm, SolutionOn.ricci, SolutionOn.family,
        SolutionFamily.ricci_apply, SolutionFamily.ricciAt, metricRicci_apply]
    exact gradientFun_mdiffAt (I := I) (g_ext (t : ℝ)) hsmooth x

end DifferentialGeometry.PDE.RicciFlow
