/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Exponential.MinimizingGeodesic
import ReasLib.Geometry.DifferentialGeometry.Topology.FiberBundle.Separation

/-! # Distances along minimizing geodesics

We bound the distance between two points on a geodesic by the length of the segment.
For a unit-speed geodesic realizing the distance to a set, we also compute the
remaining distance and construct a unit initial vector for distinct endpoints.
-/

noncomputable section

open Set Filter Bundle Manifold
open scoped Topology Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Topology

open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.HopfRinow
open DifferentialGeometry.Integral.Measure

open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

protected theorem Internal.dist_intrinsicGeodesic_le
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
    (p : M) (v : TangentSpace I p) {s t : ℝ} (hst : s ≤ t) :
    dist (intrinsicGeodesic g hEnorm p v s) (intrinsicGeodesic g hEnorm p v t) ≤
      Real.sqrt (g.inner p v v) * (t - s) := by
  have h := intrinsicGeodesic_riemannianEDist_le g hEnorm p v hst
  rw [← IsRiemannianManifold.out (I := I), edist_dist] at h
  exact (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (Real.sqrt_nonneg _) (sub_nonneg.mpr hst))).mp h

protected theorem Internal.dist_intrinsicGeodesic_le_of_nonneg
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) (v : TangentSpace I p) {t : ℝ} (ht : 0 ≤ t) :
    dist p (intrinsicGeodesic (I := I) g hEnorm p v t)
      ≤ Real.sqrt (g.inner p v v) * t := by
  have h := Internal.dist_intrinsicGeodesic_le (I := I) g hEnorm p v ht
  rwa [intrinsicGeodesic_zero, sub_zero] at h

protected theorem Internal.infDist_intrinsicGeodesic_of_minimizing
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    {B : Set M} {x : M} {u : TangentSpace I x} (hu : g.inner x u u = 1)
    (hmem : intrinsicGeodesic (I := I) g hEnorm x u (Metric.infDist x B) ∈ B)
    {t : ℝ} (ht0 : 0 ≤ t) (htl : t ≤ Metric.infDist x B) :
    dist x (intrinsicGeodesic (I := I) g hEnorm x u t) = t ∧
      Metric.infDist (intrinsicGeodesic (I := I) g hEnorm x u t) B
        = Metric.infDist x B - t := by
  let l : ℝ := Metric.infDist x B
  let τ : ℝ → M := intrinsicGeodesic (I := I) g hEnorm x u
  have hsp : Real.sqrt (g.inner x u u) = 1 := by rw [hu, Real.sqrt_one]
  have h1 : dist x (τ t) ≤ t := by
    simpa only [τ, hsp, one_mul] using
      Internal.dist_intrinsicGeodesic_le_of_nonneg g hEnorm x u ht0
  have h2 : dist (τ t) (τ l) ≤ l - t := by
    simpa only [τ, hsp, one_mul] using
      Internal.dist_intrinsicGeodesic_le g hEnorm x u htl
  have h3 : l ≤ dist x (τ l) := Metric.infDist_le_dist_of_mem hmem
  have hxt : dist x (τ t) = t := by
    linarith only [h1, h2, h3, dist_triangle x (τ t) (τ l)]
  refine ⟨hxt, le_antisymm ?_ ?_⟩
  · exact (Metric.infDist_le_dist_of_mem (x := τ t) hmem).trans h2
  · have h : Metric.infDist x B ≤ Metric.infDist (τ t) B + dist x (τ t) :=
      Metric.infDist_le_infDist_add_dist
    rw [hxt] at h
    exact sub_le_iff_le_add.mpr h

theorem soul_unit_minimizing_initial
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p q : M) (hd : 0 < dist p q) :
    ∃ u : TangentSpace I p, g.inner p u u = 1 ∧
      intrinsicGeodesic (I := I) g hEnorm p u (dist p q) = q := by
  have hfin : riemannianEDist I p q ≠ ⊤ := by
    rw [← IsRiemannianManifold.out (I := I)]
    exact edist_ne_top p q
  obtain ⟨v, hv, hlen⟩ := minExp_of_ne_top (I := I) g hEnorm p q hfin
  rw [← IsRiemannianManifold.out (I := I), edist_dist,
    ENNReal.toReal_ofReal dist_nonneg] at hlen
  let d : ℝ := dist p q
  let u : TangentSpace I p := d⁻¹ • v
  have hsq : g.inner p v v = d ^ 2 := by
    rw [← Real.sq_sqrt (metric_inner_self_nonneg (I := I) g p v), hlen]
  have hu : g.inner p u u = 1 := by
    dsimp only [u]
    rw [SmoothRiemannianMetric.metric_inner_smul_self (I := I) g p d⁻¹ v, hsq, ← mul_pow,
      inv_mul_cancel₀ hd.ne', one_pow]
  have hsmul : d • u = v := by
    dsimp only [u]
    rw [smul_smul, mul_inv_cancel₀ hd.ne', one_smul]
  refine ⟨u, hu, ?_⟩
  calc
    _ = expMapIntrinsic (I := I) g hEnorm p (d • u) := by
      rw [expMapIntrinsic_def]
      exact (intrinsicGeodesic_smul (I := I) g hEnorm p u d).symm
    _ = q := by rw [hsmul, hv]

end DifferentialGeometry.Geometry.Topology
