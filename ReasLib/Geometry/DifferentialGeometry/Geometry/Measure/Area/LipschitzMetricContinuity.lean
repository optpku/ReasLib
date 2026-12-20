/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Measure.Area.MetricContinuity
import ReasLib.Geometry.DifferentialGeometry.Geometry.Metric.Family.Basic

noncomputable section

open Set Filter Function ContinuousMap Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T3Space M]

theorem continuous_leastSpanningArea_metric_family {T : Type*} [TopologicalSpace T]
    (G : T → SmoothRiemannianMetric I M)
    (hG : Continuous (fun p : T × TangentBundle I M =>
      (G p.1).inner p.2.proj p.2.2 p.2.2))
    (γ : freeLoop M) :
    Continuous (fun t => leastSpanningArea (G t) γ) := by
  apply continuous_iff_continuousAt.mpr
  intro t₀
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let A := leastSpanningArea (G t₀) γ
  have hA : 0 ≤ A := leastSpanningArea_nonneg _ _
  let δ : ℝ := min (1 / 2) (ε / (2 * (A + 1)))
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ1 : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hδA : δ * A < ε := by
    have hb := (le_div_iff₀ (by positivity : 0 < 2 * (A + 1))).mp
      (min_le_right (1 / 2 : ℝ) (ε / (2 * (A + 1))))
    change δ * (2 * (A + 1)) ≤ ε at hb
    nlinarith
  filter_upwards [eventually_metric_quad_bounds G hG t₀ hδ] with t ht
  have herr := leastSpanningArea_metric_relative_error (G t₀) (G t) hδ hδ1
    (fun x v => (ht x v).1) (fun x v => (ht x v).2)
    γ
  rw [Real.dist_eq]
  exact herr.trans_lt hδA

theorem continuous_leastSpanningArea_of_metricFamilySmoothOn
    {D : RealTimeInterval} (G : ℝ → SmoothRiemannianMetric I M)
    (hG : MetricFamilySmoothOn (I := I) (M := M) D G)
    (γ : freeLoop M) :
    Continuous (fun t : D.carrier => leastSpanningArea (G t) γ) := by
  apply continuous_leastSpanningArea_metric_family (fun t : D.carrier => G t) ?_ γ
  exact metricTimeBundleQuad_cont_of_metricFamilySmoothOn G hG (fun _ hx => hx)

end DifferentialGeometry.Geometry
