/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.Inner

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.CheegerGromovCompactness

open Bundle Filter Manifold Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle
open scoped _root_.Topology ContDiff Manifold

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

variable {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
  {L : PointedRiemannianManifold.{u, uE, uH} (I := I)} {subseq : ℕ → ℕ}
  (Phi : PointedRiemannianConvergenceMaps (I := I) X L subseq)

attribute [local instance] PointedRiemannianManifold.topology
attribute [local instance] DifferentialGeometry.CheegerGromovCompactness.PointedRiemannianManifold.charted
attribute [local instance] DifferentialGeometry.CheegerGromovCompactness.PointedRiemannianManifold.smooth
attribute [local instance] DifferentialGeometry.CheegerGromovCompactness.PointedRiemannianManifold.t2
attribute [local instance] DifferentialGeometry.CheegerGromovCompactness.PointedRiemannianManifold.sigmaCompact

attribute [local instance] PointedRiemannianSeq.objTopology

attribute [local instance] metricSourceDomainTopology
attribute [local instance] DifferentialGeometry.CheegerGromovCompactness.metricSourceDomainChartedSpace
attribute [local instance] DifferentialGeometry.CheegerGromovCompactness.metric_source_domain_smooth
attribute [local instance] DifferentialGeometry.CheegerGromovCompactness.metric_source_domain_t2
attribute [local instance] DifferentialGeometry.CheegerGromovCompactness.PointedRiemannianConvergenceMaps.sigmaCompactSource

attribute [local instance] metricTargetDomainTopology
attribute [local instance] DifferentialGeometry.CheegerGromovCompactness.metricTargetDomainChartedSpace
attribute [local instance] DifferentialGeometry.CheegerGromovCompactness.metric_target_domain_smooth
attribute [local instance] DifferentialGeometry.CheegerGromovCompactness.metric_target_domain_t2
attribute [local instance] DifferentialGeometry.CheegerGromovCompactness.PointedRiemannianConvergenceMaps.sigmaCompactTarget

variable {Phi}

omit [I.Boundaryless] in
theorem pointed_metric_eventually_quadratic_bounds
    {K : Set L.M} (hK : IsCompact K)
    (hconv : metricSourceConvergesOn (I := I) Phi
      (CanonicalMetricCompactness.canonicalSourceData Phi) K 0)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∀ᶠ k in atTop, K ⊆ Phi.source k ∧ ∀ x ∈ K, ∀ v : TangentSpace I x,
      (1 - epsilon) * L.metric.inner x v v ≤
        (X.obj (subseq k)).metric.inner (Phi.map k x)
          (mfderiv I I (Phi.map k) x v) (mfderiv I I (Phi.map k) x v) ∧
      (X.obj (subseq k)).metric.inner (Phi.map k x)
          (mfderiv I I (Phi.map k) x v) (mfderiv I I (Phi.map k) x v) ≤
        (1 + epsilon) * L.metric.inner x v v := by
  let n : ℝ := Module.finrank ℝ E
  have hn : 0 ≤ n := Nat.cast_nonneg _
  obtain ⟨k0, hk0⟩ := hconv (epsilon / (n + 1)) (by positivity)
  filter_upwards [eventually_ge_atTop k0] with k hk
  obtain ⟨hsource, hsup⟩ := hk0 k hk
  refine ⟨hsource, fun x hx v => ?_⟩
  let xu : MetricSourceDomain (I := I) Phi k := ⟨x, hsource hx⟩
  let gU := L.metric.restrictOpen (I := I) (metricSourceOpenSubset Phi k)
  let hU := Diffeomorph.pullbackMetric (I := I)
    ((X.obj (subseq k)).metric.restrictOpen (I := I) (metricTargetOpenSubset Phi k))
    (metricSourceTargetDiffeomorph Phi k)
  have hcompact : IsCompact (metricSourceCompactSet (I := I) Phi k K) :=
    metric_source_compact_set_is_compact (I := I) Phi k hK hsource
  change metricDerivNormSupOn (I := I)
    (metricSourceCompactSet (I := I) Phi k K) 0 hU gU gU < _ at hsup
  have hpoint := (derivNorm_le_sup (I := I) hcompact (le_refl 0)
    hU gU gU (x := xu) hx).trans_lt hsup
  have hbound := metricQuadFormDiff_le_metricDerivNorm (I := I) hU gU gU xu v
  have hpull : hU.inner xu v v = (X.obj (subseq k)).metric.inner (Phi.map k x)
      (mfderiv I I (Phi.map k) x v) (mfderiv I I (Phi.map k) x v) := by
    dsimp only [hU]
    erw [Diffeomorph.pullbackMetric_inner]
    change (X.obj (subseq k)).metric.inner _ _ _ = _
    erw [metric_source_target_diffeomorph_mfderiv]
    rfl
  change |hU.inner xu v v - L.metric.inner x v v| ≤
    n * metricDerivNorm (I := I) 0 hU gU gU xu * L.metric.inner x v v at hbound
  rw [hpull] at hbound
  have hnn : 0 ≤ L.metric.inner x v v := by
    by_cases hv : v = 0
    · simp [hv]
    · exact (L.metric.pos x v hv).le
  have hsmall : n * metricDerivNorm (I := I) 0 hU gU gU xu ≤ epsilon := by
    calc
      _ ≤ n * (epsilon / (n + 1)) := mul_le_mul_of_nonneg_left hpoint.le hn
      _ ≤ epsilon := by
        rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < n + 1)]
        nlinarith
  have hb := hbound.trans (mul_le_mul_of_nonneg_right hsmall hnn)
  have hbs := abs_le.mp hb
  exact ⟨by nlinarith [hbs.1], by nlinarith [hbs.2]⟩

end DifferentialGeometry.CheegerGromovCompactness
end
