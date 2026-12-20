/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Metric.QuadraticBounds.TimeSlab
import Mathlib.Topology.Compactness.Compact

noncomputable section

open DifferentialGeometry.Tensor0SBundle
open Bundle Set Filter Manifold DifferentialGeometry
open scoped Topology ContDiff Manifold

namespace DifferentialGeometry.Geometry

variable {T E : Type*} [TopologicalSpace T]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M]

theorem eventually_metric_quad_error
    (G : T → SmoothRiemannianMetric I M)
    (hG : Continuous (fun p : T × TangentBundle I M =>
      (G p.1).inner p.2.proj p.2.2 p.2.2)) (t₀ : T) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝 t₀, ∀ (x : M) (v : TangentSpace I x),
      |(G t).inner x v v - (G t₀).inner x v v| ≤ ε * (G t₀).inner x v v := by
  have hcont : Continuous (fun p : T × MetricUnitTangent (G t₀) =>
      (G p.1).inner (MetricUnitTangent.base p.2) (MetricUnitTangent.vec p.2)
        (MetricUnitTangent.vec p.2)) :=
    hG.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  have hu : ∀ᶠ t in 𝓝 t₀, ∀ u : MetricUnitTangent (G t₀),
      |(G t).inner (MetricUnitTangent.base u) (MetricUnitTangent.vec u)
        (MetricUnitTangent.vec u) - 1| < ε := by
    have he := (metricUnit_compact (G t₀)).eventually_forall_of_forall_eventually
      (x₀ := t₀) (P := fun t u => |(G t).inner (MetricUnitTangent.base u)
        (MetricUnitTangent.vec u) (MetricUnitTangent.vec u) - 1| < ε) (fun u _ => ?_)
    · filter_upwards [he] with t ht u
      exact ht u (mem_univ u)
    · apply ((hcont.sub continuous_const).abs.continuousAt).eventually_lt_const
      simpa only [Pi.sub_apply, MetricUnitTangent.unit, sub_self, abs_zero] using hε

  filter_upwards [hu] with t ht
  have heval (x : M) (v : TangentSpace I x) :
      quad02 (Tensor0SBundle.metricTensorField (G t) x -
        Tensor0SBundle.metricTensorField (G t₀) x) v =
      (G t).inner x v v - (G t₀).inner x v v := by
    unfold quad02
    rw [sub_apply, Tensor0SBundle.metricTensorField_apply,
      Tensor0SBundle.metricTensorField_apply]
  have hall := unitAbsBound_to_all (G t₀)
    (fun x ↦ Tensor0SBundle.metricTensorField (G t) x -
      Tensor0SBundle.metricTensorField (G t₀) x) (C := ε) (by
    intro p
    rw [heval, MetricUnitTangent.unit]
    exact (ht p).le)
  simpa only [heval] using hall

theorem eventually_metric_quad_bounds
    (G : T → SmoothRiemannianMetric I M)
    (hG : Continuous (fun p : T × TangentBundle I M =>
      (G p.1).inner p.2.proj p.2.2 p.2.2)) (t₀ : T) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝 t₀, ∀ (x : M) (v : TangentSpace I x),
      (1 - ε) * (G t₀).inner x v v ≤ (G t).inner x v v ∧
        (G t).inner x v v ≤ (1 + ε) * (G t₀).inner x v v := by
  filter_upwards [eventually_metric_quad_error G hG t₀ hε] with t ht x v
  have h := abs_le.mp (ht x v)
  constructor <;> linarith

end DifferentialGeometry.Geometry
