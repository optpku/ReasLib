/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Metric.Family.Continuity
import ReasLib.Geometry.DifferentialGeometry.Geometry.Metric.Family.ChartCurvature.JointSmoothness
import ReasLib.Geometry.DifferentialGeometry.Analysis.Calculus.TimeJet.Commutation
import ReasLib.Geometry.DifferentialGeometry.Geometry.Connection.ChartBridge.Connection.Christoffel
import ReasLib.Geometry.DifferentialGeometry.Geometry.Connection.LeviCivita.Chart.Local
import ReasLib.Geometry.DifferentialGeometry.Geometry.Metric.Family.Regularity.Pair

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Curvature

open Bundle Set
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology BigOperators

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M]

namespace MetricFamilySmoothOn

omit [CompleteSpace E] in
theorem chartGramOnE_contDiffOn
    {D : RealTimeInterval}
    {g_fam : Real → SmoothRiemannianMetric I M}
    (hG : MetricFamilySmoothOn (I := I) (M := M) D g_fam)
    {J : Set Real} (hJ : J ⊆ D.regular) (α : M)
    (i j : Fin (Module.finrank Real E)) :
    ContDiffOn Real ∞
      (fun p : Real × E => chartGramOnE (I := I) (g_fam p.1) α i j p.2)
      (J ×ˢ interior (extChartAt I α).target) := by
  exact (Tensor.Coordinates.contDiffOn_comp_prod_extChartAt_symm α
    (hG.chartGramMatrix_contMDiffOn hJ α i j)).mono (Set.prod_mono_right interior_subset)

omit [CompleteSpace E] in
@[deprecated_arg hJ _hJ (since := "2026-12-15"),
  deprecated_arg hk _hk (since := "2026-12-15")]
theorem chartGram_jet_continuousOn
    {D : RealTimeInterval}
    {g_fam : Real → SmoothRiemannianMetric I M}
    (hG : MetricFamilySmoothOn (I := I) (M := M) D g_fam)
    {J : Set Real} (hJreg : J ⊆ D.regular) (_hJ : UniqueDiffOn Real J)
    (α : M) {S : Set (Real × M)}
    (hS : S ⊆ J ×ˢ chartLeviCivitaGoodSet (I := I) α)
    (k : Nat) (_hk : k ≤ 2) (i j : Fin (Module.finrank Real E)) :
    ContinuousOn
      (fun q : Real × M =>
        iteratedFDeriv Real k
          (chartGramOnE (I := I) (g_fam q.1) α i j)
          (extChartAt I α q.2)) S := by
  have hF := chartGramOnE_contDiffOn (I := I) hG hJreg α i j
  exact (contMDiffOn_iteratedFDeriv_comp_prod_extChartAt hF hS k).continuousOn

omit [CompleteSpace E] in
@[deprecated_arg hJ _hJ (since := "2026-12-15")]
theorem chartGramPartialOnE_contDiffOn
    {D : RealTimeInterval}
    {g_fam : Real → SmoothRiemannianMetric I M}
    (hG : MetricFamilySmoothOn (I := I) (M := M) D g_fam)
    {J : Set Real} (hJreg : J ⊆ D.regular) (_hJ : UniqueDiffOn Real J)
    (α : M) (m i j : Fin (Module.finrank Real E)) :
    ContDiffOn Real ∞
      (fun p : Real × E =>
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartGramOnE (I := I) (g_fam p.1) α i j) p.2)
      (J ×ˢ interior (extChartAt I α).target) := by
  have hF := chartGramOnE_contDiffOn (I := I) hG hJreg α i j
  exact Tensor.Coordinates.partialDeriv.contDiffOn_prod hF isOpen_interior m

omit [CompleteSpace E] in
theorem chartInvGramOnE_contDiffOn
    {D : RealTimeInterval}
    {g_fam : Real → SmoothRiemannianMetric I M}
    (hG : MetricFamilySmoothOn (I := I) (M := M) D g_fam)
    {J : Set Real} (hJreg : J ⊆ D.regular) (α : M)
    (a b : Fin (Module.finrank Real E)) :
    ContDiffOn Real ∞
      (fun p : Real × E => chartInvGramOnE (I := I) (g_fam p.1) α a b p.2)
      (J ×ˢ interior (extChartAt I α).target) := by
  intro p hp
  have h := ChartGramSmoothWithinAt.of_contDiffOn (I := I) (g := g_fam) (α := α) (p := p)
    (chartGramOnE_contDiffOn (I := I) hG hJreg α) hp
  exact h.inv a b

omit [CompleteSpace E] in
theorem chartInvGramOnE_continuousOn
    {D : RealTimeInterval}
    {g_fam : Real → SmoothRiemannianMetric I M}
    (hG : MetricFamilySmoothOn (I := I) (M := M) D g_fam)
    {J : Set Real} (hJreg : J ⊆ D.regular) (α : M)
    (a b : Fin (Module.finrank Real E)) :
    ContinuousOn
      (fun p : Real × E => chartInvGramOnE (I := I) (g_fam p.1) α a b p.2)
      (J ×ˢ interior (extChartAt I α).target) :=
  (chartInvGramOnE_contDiffOn (I := I) hG hJreg α a b).continuousOn

omit [CompleteSpace E] in
@[deprecated_arg hJ _hJ (since := "2026-12-15")]
theorem chartChristoffelOnE_contDiffOn
    {D : RealTimeInterval}
    {g_fam : Real → SmoothRiemannianMetric I M}
    (hG : MetricFamilySmoothOn (I := I) (M := M) D g_fam)
    {J : Set Real} (hJreg : J ⊆ D.regular) (_hJ : UniqueDiffOn Real J)
    (α : M) (i j k : Fin (Module.finrank Real E)) :
    ContDiffOn Real ∞
      (fun p : Real × E => chartChristoffel (I := I) (g_fam p.1) α i j k p.2)
      (J ×ˢ interior (extChartAt I α).target) := by
  intro p hp
  have h := ChartGramSmoothWithinAt.of_contDiffOn (I := I) (g := g_fam) (α := α) (p := p)
    (chartGramOnE_contDiffOn (I := I) hG hJreg α) hp
  exact h.christoffel i j k

omit [CompleteSpace E] in
theorem chartChristoffelOnE_continuousOn
    {D : RealTimeInterval}
    {g_fam : Real → SmoothRiemannianMetric I M}
    (hG : MetricFamilySmoothOn (I := I) (M := M) D g_fam)
    {J : Set Real} (hJreg : J ⊆ D.regular) (hJ : UniqueDiffOn Real J)
    (α : M) (i j k : Fin (Module.finrank Real E)) :
    ContinuousOn
      (fun p : Real × E => chartChristoffel (I := I) (g_fam p.1) α i j k p.2)
      (J ×ˢ interior (extChartAt I α).target) :=
  (chartChristoffelOnE_contDiffOn (I := I) hG hJreg hJ α i j k).continuousOn

end MetricFamilySmoothOn

end DifferentialGeometry.Geometry.Curvature
