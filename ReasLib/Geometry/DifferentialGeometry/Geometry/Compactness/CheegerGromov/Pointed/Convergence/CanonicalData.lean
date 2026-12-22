/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bennett Chow, OpenAI
Source: https://github.com/qinz1yang/differential-geometry
-/
import ReasLib.Geometry.DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.MetricSource

/-! Reference metric and source data for pointed convergence.
The comparison estimates and the compactness construction both use the
restriction of the limit metric on each open source domain. -/

set_option autoImplicit false

noncomputable section
open scoped Manifold ContDiff

universe u uE uH

namespace DifferentialGeometry.CheegerGromovCompactness.CanonicalMetricCompactness

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

/-- Restrict the limit metric to the source of a convergence map. -/
noncomputable def canonicalReferenceMetric
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {L : PointedRiemannianManifold.{u, uE, uH} (I := I)}
    {subseq : ℕ → ℕ}
    (Phi : PointedRiemannianConvergenceMaps (I := I) X L subseq) (k : ℕ) :
    letI : TopologicalSpace (MetricSourceDomain (I := I) Phi k) :=
      metricSourceDomainTopology (I := I) Phi k
    letI : ChartedSpace H (MetricSourceDomain (I := I) Phi k) :=
      metricSourceDomainChartedSpace (I := I) Phi k
    letI : IsManifold I ∞ (MetricSourceDomain (I := I) Phi k) :=
      metric_source_domain_smooth (I := I) Phi k
    SmoothRiemannianMetric I (MetricSourceDomain (I := I) Phi k) := by
  letI : TopologicalSpace L.M := L.topology
  letI : ChartedSpace H L.M := L.charted
  letI : T2Space L.M := L.t2
  letI : IsManifold I ∞ L.M := L.smooth
  letI : TopologicalSpace (MetricSourceDomain (I := I) Phi k) :=
    metricSourceDomainTopology (I := I) Phi k
  letI : ChartedSpace H (MetricSourceDomain (I := I) Phi k) :=
    metricSourceDomainChartedSpace (I := I) Phi k
  letI : T2Space (MetricSourceDomain (I := I) Phi k) :=
    metric_source_domain_t2 (I := I) Phi k
  letI : IsManifold I ∞ (MetricSourceDomain (I := I) Phi k) :=
    metric_source_domain_smooth (I := I) Phi k
  exact L.metric.restrictOpen (I := I) (metricSourceOpenSubset (I := I) Phi k)

/-- Source data with reference metric equal to the restricted limit metric. -/
noncomputable def canonicalSourceData
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {L : PointedRiemannianManifold.{u, uE, uH} (I := I)}
    {subseq : Nat -> Nat}
    (Phi : PointedRiemannianConvergenceMaps (I := I) X L subseq) (k : Nat) :
    MetricSourceData (I := I) Phi k :=
  MetricSourceData.ofRestrictPullback (I := I)
    (Φ := Phi) (k := k) (PointedRiemannianConvergenceMaps.isSigmaCompact_source (I := I) Phi k)
    (canonicalReferenceMetric (I := I) Phi k)

/-- The canonical pullback uses the restricted limit metric as its reference. -/
theorem canonicalSourceData_referenceMetric_eq_limitMetric
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {L : PointedRiemannianManifold.{u, uE, uH} (I := I)}
    {phi : ℕ → ℕ}
    (Ψ : PointedRiemannianConvergenceMaps (I := I) X L phi) (k : ℕ) :
    let D := canonicalSourceData (I := I) Ψ k
    letI : TopologicalSpace (MetricSourceDomain (I := I) Ψ k) := D.topology
    letI : ChartedSpace H (MetricSourceDomain (I := I) Ψ k) := D.charted
    letI : IsManifold I ∞ (MetricSourceDomain (I := I) Ψ k) := D.smooth
    D.referenceMetric = D.limitMetric := by
  rfl

end DifferentialGeometry.CheegerGromovCompactness.CanonicalMetricCompactness
