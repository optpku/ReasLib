/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.PointedFlowSlices
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.PointedCurvatureOperator
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.Compactness.SelectedScalarNormalization
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.PointedNoncollapse
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.Estimates.ScalarPositivity

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

open Bundle Filter _root_.Manifold
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Tensor0SBundle
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff _root_.Topology

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

section MetricImages

variable [NeZero (Module.finrank ℝ E)]
  {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
  {L : PointedRiemannianManifold.{u, uE, uH} (I := I)} {phi : ℕ → ℕ}
  {Phi : PointedRiemannianConvergenceMaps (I := I) X L phi}

attribute [local instance] DifferentialGeometry.CheegerGromovCompactness.PointedRiemannianManifold.topology

attribute [local instance] DifferentialGeometry.CheegerGromovCompactness.PointedRiemannianManifold.charted
attribute [local instance] DifferentialGeometry.CheegerGromovCompactness.PointedRiemannianManifold.smooth
attribute [local instance] DifferentialGeometry.CheegerGromovCompactness.PointedRiemannianManifold.t2
attribute [local instance] DifferentialGeometry.CheegerGromovCompactness.PointedRiemannianManifold.sigmaCompact

attribute [local instance] DifferentialGeometry.CheegerGromovCompactness.PointedRiemannianSeq.objTopology


/-- A fixed point of the limit has eventually bounded distance from the basepoint
in the approximating manifolds. -/
theorem eventually_bounded_dist_to_pointed_image
    (C : MetricConvergenceData (I := I) Phi)
    (hcanonical : ∀ k, C.domain k = CanonicalMetricCompactness.canonicalSourceData Phi k)
    (hcomplete : MetricComplete (I := I) L) (hconnected : ConnectedSpace L.M)
    (y : L.M) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ k in atTop,
      (riemannianEDistOf (I := I) (X.obj (phi k)).metric
        (X.obj (phi k)).basepoint (Phi.map k y)).toReal ≤ A := by
  let _ : ConnectedSpace L.M := hconnected
  let _ : IsManifold I 1 L.M := IsManifold.of_le (n := ∞) (by decide)
  let _ : RiemannianBundle (fun z : L.M => TangentSpace I z) :=
    ⟨L.metric.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E (fun z : L.M => TangentSpace I z) :=
    ⟨⟨L.metric.inner, L.metric.contMDiff.continuous, by intro z v w; rfl⟩⟩
  have hfinite : riemannianEDistOf (I := I) L.metric L.basepoint y ≠ ⊤ := by
    change riemannianEDist I L.basepoint y ≠ ⊤
    exact DifferentialGeometry.Geometry.Riemannian.Exponential.riemannianEDist_ne_top
      (I := I) L.basepoint y
  let d : ℝ := (riemannianEDistOf (I := I) L.metric L.basepoint y).toReal
  let R : ℝ := d + 1
  have hd : 0 ≤ d := ENNReal.toReal_nonneg
  have hR : 0 < R := by dsimp only [R]; linarith
  have hy : riemannianEDistOf (I := I) L.metric L.basepoint y < ENNReal.ofReal R := by
    rw [← ENNReal.ofReal_toReal hfinite]
    exact (ENNReal.ofReal_lt_ofReal_iff hR).2 (by change d < d + 1; linarith)
  have hreference (k : ℕ) : (C.domain k).referenceMetric = (C.domain k).limitMetric := by
    rw [hcanonical k]
    rfl
  have hmetricComplete : RiemannianMetricComplete (I := I) L.metric := by
    refine ⟨?_⟩
    exact MetricComplete.complete (I := I) L hcomplete
  have hcompact : IsCompact (riemannianClosedBallOf (I := I) L.metric L.basepoint R) :=
    RiemannianMetricComplete.closedEBall_isCompact hmetricComplete L.basepoint R
  obtain ⟨k0, hk0⟩ := exists_pointed_full_ambient_quadratic_control C hreference
    (riemannianClosedBallOf (I := I) L.metric L.basepoint R) hcompact 1 zero_lt_one
  refine ⟨2 * R, mul_pos (by norm_num) hR, ?_⟩
  filter_upwards [eventually_ge_atTop k0] with k hk
  let f := Phi.partialDiffeomorph k
  have hupper : ∀ z ∈ riemannianClosedBallOf (I := I) L.metric L.basepoint R,
      ∀ v : TangentSpace I z,
      (X.obj (phi k)).metric.inner (f z)
          (mfderiv I I (f : L.M → (X.obj (phi k)).M) z v)
          (mfderiv I I (f : L.M → (X.obj (phi k)).M) z v) ≤
        (2 : ℝ) ^ 2 * L.metric.inner z v v := by
    intro z hz v
    have herror := (abs_le.mp ((hk0 k hk).2 z hz v)).2
    change (X.obj (phi k)).metric.inner (f z)
        (mfderiv I I (f : L.M → (X.obj (phi k)).M) z v)
        (mfderiv I I (f : L.M → (X.obj (phi k)).M) z v) -
      L.metric.inner z v v ≤ 1 * L.metric.inner z v v at herror
    have hnonneg : 0 ≤ L.metric.inner z v v := by
      by_cases hv : v = 0
      · simp [hv]
      · exact (L.metric.pos z v hv).le
    nlinarith
  have hmap := edistOf_map_le_of_metric_upper_on_ball L.metric (X.obj (phi k)).metric
    f L.basepoint y hR (by norm_num : (0 : ℝ) < 2) (hk0 k hk).1 hupper hy
  have hbase : f L.basepoint = (X.obj (phi k)).basepoint := Phi.basepoint_map k
  rw [hbase] at hmap
  have hreal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfinite) hmap
  have hbound : (riemannianEDistOf (I := I) (X.obj (phi k)).metric
      (X.obj (phi k)).basepoint (Phi.map k y)).toReal ≤ 2 * d := by
    simpa only [f, d, PointedRiemannianConvergenceMaps.map,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2)]
      using hreal
  exact hbound.trans (by dsimp only [R]; linarith)

end MetricImages

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
