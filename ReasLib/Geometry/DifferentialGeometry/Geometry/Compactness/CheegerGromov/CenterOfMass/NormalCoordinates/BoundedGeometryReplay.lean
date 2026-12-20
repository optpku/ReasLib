/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Compactness.CheegerGromov.BoundedGeometry.NormalChart.BallBounds
import ReasLib.Geometry.DifferentialGeometry.Geometry.Compactness.CheegerGromov.CenterOfMass.NormalCoordinates.BoundedGeometry

set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry
namespace CheegerGromovCompactness

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

open Bundle Manifold Set TopologicalSpace
open scoped ContDiff Manifold NNReal Topology
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open DifferentialGeometry.Integral.DivergenceTheorem

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]

open scoped NormalChartData

namespace SeqBallNormalChartData

variable {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
variable {hd : InjectivityRadiusDecay (I := I) X}
variable (d : SeqBallNormalChartData (I := I) X hd) (k : Nat)
variable (hcomplete : MetricComplete (I := I) (X.obj k))
variable (hconn : letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      ConnectedSpace (X.obj k).M)
variable (x : (X.obj k).M)

include hcomplete hconn in
omit [CompleteSpace E] in
theorem halfCage_ctrl
    {ρ : Real} {y pt : (X.obj k).M} :
    withCompleteChart E H I (X.obj k) hcomplete hconn in
    0 < ρ →
    ρ ≤ (d.chart k x).radius →
    max (riemannianEDist I x y) (riemannianEDist I x pt) <
      ENNReal.ofReal (ρ / 2) →
    y ∈ (d.chart k x).restrictBall.target ∧
      ‖(d.chart k x).inv y‖ < ρ ∧
      riemannianEDist I y pt < ENNReal.ofReal ρ :=
  d.toNormalChartData.halfCage_ctrl k hcomplete hconn x (ρ := ρ) (y := y) (pt := pt)

omit [CompleteSpace E] in
theorem halfSqDist_contMDiffOn
    {q : NNReal} {δ ρ : Real}
    {e : OpenPartialHomeomorph (E × E) (E × E)}
    (hq : 0 < q)
    (he : IsNormalDiag (I := I) (X.obj k) hcomplete hconn
      x q δ e (c := d.chart k x))
    (hf : NormalDiagFence (I := I) (X.obj k) x q e
      (c := d.chart k x))
    (mb : d.toNormalChartData.BoundsAt k x)
    {pt : (X.obj k).M} :
    withCompleteChart E H I (X.obj k) hcomplete hconn in
    letI : MetricSpace (X.obj k).M :=
      HopfRinow.riemMetricSpace (I := I) (M := (X.obj k).M)
    mb.radius = (d.chart k x).radius / 4 →
    0 < ρ →
    2 * ρ < (q : Real) →
    ρ ≤ (d.chart k x).radius / 4 →
    ContMDiffOn I 𝓘(Real) ∞ (CenterOfMass.halfSqDist pt)
      {y : (X.obj k).M |
        max (riemannianEDist I x y) (riemannianEDist I x pt) <
          ENNReal.ofReal (ρ / 2)} :=
    d.toNormalChartData.halfSqDist_contMDiffOn k hcomplete hconn x
      (d.toNormalChartData.chartRadiusAt k x / 4) ⟨le_rfl, d.toNormalChartData.quarter_radius_le k x⟩
      (pt := pt) (ρ := ρ) hq he hf mb

omit [CompleteSpace E] in
theorem grad_half
    {q : NNReal} {δ ρ : Real}
    {e : OpenPartialHomeomorph (E × E) (E × E)}
    (hq : 0 < q)
    (he : IsNormalDiag (I := I) (X.obj k) hcomplete hconn
      x q δ e (c := d.chart k x))
    (hf : NormalDiagFence (I := I) (X.obj k) x q e
      (c := d.chart k x))
    (mb : d.toNormalChartData.BoundsAt k x)
    {y pt : (X.obj k).M} :
    withCompleteChart E H I (X.obj k) hcomplete hconn in
    letI : MetricSpace (X.obj k).M :=
      HopfRinow.riemMetricSpace (I := I) (M := (X.obj k).M)
    mb.radius = (d.chart k x).radius / 4 →
    0 < ρ →
    2 * ρ < (q : Real) →
    ρ ≤ (d.chart k x).radius / 4 →
    max (riemannianEDist I x y) (riemannianEDist I x pt) <
      ENNReal.ofReal (ρ / 2) →
    let B := IsNormalDiag.toBranch (I := I) (X.obj k)
      hcomplete hconn x hq he
    gradientFun (I := I) (X.obj k).metric
      (CenterOfMass.halfSqDist pt) y =
        -(show TangentSpace I y from (B.inv (y, pt)).snd) :=
    d.toNormalChartData.grad_half k hcomplete hconn x
      (d.toNormalChartData.chartRadiusAt k x / 4) ⟨le_rfl, d.toNormalChartData.quarter_radius_le k x⟩
      (y := y) (pt := pt) (ρ := ρ) hq he hf mb

omit [CompleteSpace E] in
theorem hess_half
    {q : NNReal} {δ ρ : Real}
    {e : OpenPartialHomeomorph (E × E) (E × E)}
    (hq : 0 < q)
    (he : IsNormalDiag (I := I) (X.obj k) hcomplete hconn
      x q δ e (c := d.chart k x))
    (hf : NormalDiagFence (I := I) (X.obj k) x q e
      (c := d.chart k x))
    (mb : d.toNormalChartData.BoundsAt k x)
    {y pt : (X.obj k).M} :
    withCompleteChart E H I (X.obj k) hcomplete hconn in
    letI : MetricSpace (X.obj k).M :=
      HopfRinow.riemMetricSpace (I := I) (M := (X.obj k).M)
    ∀ v w : TangentSpace I y,
    mb.radius = (d.chart k x).radius / 4 →
    0 < ρ →
    2 * ρ < (q : Real) →
    ρ ≤ (d.chart k x).radius / 4 →
    max (riemannianEDist I x y) (riemannianEDist I x pt) <
      ENNReal.ofReal (ρ / 2) →
    let B := IsNormalDiag.toBranch (I := I) (X.obj k)
      hcomplete hconn x hq he
    hessFun (I := I) (X.obj k).metric
        (CenterOfMass.halfSqDist pt) y v w =
      (X.obj k).metric.inner y
        ((LeviCivita (I := I) (X.obj k).metric).toFun
          (fun z =>
            -(show TangentSpace I z from (B.inv (z, pt)).snd))
          y v) w :=
    d.toNormalChartData.hess_half k hcomplete hconn x
      (d.toNormalChartData.chartRadiusAt k x / 4) ⟨le_rfl, d.toNormalChartData.quarter_radius_le k x⟩
      (y := y) (pt := pt) (ρ := ρ) hq he hf mb

theorem inv_cov
    {q : NNReal} {δ : Real}
    {e : OpenPartialHomeomorph (E × E) (E × E)}
    (hq : 0 < q)
    (he : IsNormalDiag (I := I) (X.obj k) hcomplete hconn
      x q δ e (c := d.chart k x))
    (hf : NormalDiagFence (I := I) (X.obj k) x q e
      (c := d.chart k x))
    {z xi : E} (hw : (z, xi) ∈ e.target) (v : E) :
    withCompleteChart E H I (X.obj k) hcomplete hconn in
    z ∈ Metric.ball (0 : E) ((d.chart k x).radius / 4) →
    let c := d.chart k x
    let B := IsNormalDiag.toBranch
      (I := I) (X.obj k) hcomplete hconn x hq he
    mfderiv 𝓘(Real, E) I c.hom z
        (((DifferentialGeometry.Geometry.Curvature.metricCov (I := 𝓘(Real, E)) (M := E)
          (c.totalMetric (X.obj k).metric)).toFun
          (fun u : E => (e.symm (u, xi)).2) z) v) =
      ((DifferentialGeometry.Geometry.Curvature.metricCov
        (I := I) (M := (X.obj k).M) (X.obj k).metric).toFun
        (fun y : (X.obj k).M =>
          (B.inv (y, c.hom xi)).snd)
        (c.hom z))
        (mfderiv 𝓘(Real, E) I c.hom z v) :=
  d.toNormalChartData.inv_cov k hcomplete hconn x hq he hf hw v

theorem hess_coord
    {q : NNReal} {δ ρ : Real}
    {e : OpenPartialHomeomorph (E × E) (E × E)}
    (hq : 0 < q)
    (he : IsNormalDiag (I := I) (X.obj k) hcomplete hconn
      x q δ e (c := d.chart k x))
    (hf : NormalDiagFence (I := I) (X.obj k) x q e
      (c := d.chart k x))
    (mb : d.toNormalChartData.BoundsAt k x)
    {z xi : E} (hw : (z, xi) ∈ e.target) (v w : E) :
    withCompleteChart E H I (X.obj k) hcomplete hconn in
    letI : MetricSpace (X.obj k).M :=
      HopfRinow.riemMetricSpace (I := I) (M := (X.obj k).M)
    let c := d.chart k x
    z ∈ Metric.ball (0 : E) (c.radius / 4) →
    mb.radius = (d.chart k x).radius / 4 →
    0 < ρ →
    2 * ρ < (q : Real) →
    ρ ≤ c.radius / 4 →
    max (riemannianEDist I x (c.hom z))
        (riemannianEDist I x (c.hom xi)) <
      ENNReal.ofReal (ρ / 2) →
    let dHom := mfderiv 𝓘(Real, E) I c.hom z
    hessFun (I := I) (X.obj k).metric
        (CenterOfMass.halfSqDist (c.hom xi)) (c.hom z)
        (dHom v) (dHom w) =
      -c.metric (X.obj k).metric z
        (((DifferentialGeometry.Geometry.Curvature.metricCov
          (I := 𝓘(Real, E)) (M := E)
          (c.totalMetric (X.obj k).metric)).toFun
          (fun u : E => (e.symm (u, xi)).2) z) v) w :=
    d.toNormalChartData.hess_coord k hcomplete hconn x
      (d.toNormalChartData.chartRadiusAt k x / 4) ⟨le_rfl, d.toNormalChartData.quarter_radius_le k x⟩
      (ρ := ρ) hq he hf mb hw v w

theorem cov_expand
    {q : NNReal} {δ : Real}
    {e : OpenPartialHomeomorph (E × E) (E × E)}
    (he : IsNormalDiag (I := I) (X.obj k) hcomplete hconn
      x q δ e (c := d.chart k x))
    (mb : d.toNormalChartData.BoundsAt k x)
    {z xi : E} (hw : (z, xi) ∈ e.target) (v : E) :
    withCompleteChart E H I (X.obj k) hcomplete hconn in
    ∀ hzInner : z ∈ Metric.ball (0 : E) ((d.chart k x).radius / 4),
    (hmb : mb.radius = (d.chart k x).radius / 4) →
    let c := d.chart k x
    let hzMetric : z ∈ Metric.ball (0 : E) mb.radius := by
      rw [hmb]
      exact hzInner
    ((DifferentialGeometry.Geometry.Curvature.metricCov (I := 𝓘(Real, E)) (M := E)
        (c.totalMetric (X.obj k).metric)).toFun
        (fun u : E => (e.symm (u, xi)).2) z) v =
      fderiv Real (fun u : E => (e.symm (u, xi)).2) z v +
        MetricKoszul.koszulVec
          (mb.equiv.coercive (X.obj k).metric hzMetric)
          (fderiv Real (c.metric (X.obj k).metric) z)
          v (e.symm (z, xi)).2 :=
    d.toNormalChartData.cov_expand k hcomplete hconn x
      (d.toNormalChartData.chartRadiusAt k x / 4) ⟨le_rfl, d.toNormalChartData.quarter_radius_le k x⟩
      he mb hw v

theorem hess_lower
    {q eta : NNReal} {δ ρ : Real}
    {e : OpenPartialHomeomorph (E × E) (E × E)}
    (hq : 0 < q)
    (he : IsNormalDiag (I := I) (X.obj k) hcomplete hconn
      x q δ e (c := d.chart k x))
    (hf : NormalDiagFence (I := I) (X.obj k) x q e
      (c := d.chart k x))
    (happrox : ApproximatesLinearOn (e.symm : E × E → E × E)
      ((PhaseFlow.freeDiagCLE (E := E)).symm :
        (E × E) →L[Real] (E × E)) e.target eta)
    (mb : d.toNormalChartData.BoundsAt k x)
    (CB : Real)
    {z xi : E} (hw : (z, xi) ∈ e.target) (v : E) :
    withCompleteChart E H I (X.obj k) hcomplete hconn in
    letI : MetricSpace (X.obj k).M :=
      HopfRinow.riemMetricSpace (I := I) (M := (X.obj k).M)
    let c := d.chart k x
    z ∈ Metric.ball (0 : E) (c.radius / 4) →
    (hmb : mb.radius = (d.chart k x).radius / 4) →
    (hCB : mb.C 1 ≤ CB) →
    0 < ρ →
    2 * ρ < (q : Real) →
    ρ ≤ c.radius / 4 →
    max (riemannianEDist I x (c.hom z))
        (riemannianEDist I x (c.hom xi)) <
      ENNReal.ofReal (ρ / 2) →
    let dHom := mfderiv 𝓘(Real, E) I c.hom z
    (1 - 4 * (eta : Real) - 12 * CB * (q : Real)) *
        c.metric (X.obj k).metric z v v ≤
      hessFun (I := I) (X.obj k).metric
        (CenterOfMass.halfSqDist (c.hom xi)) (c.hom z)
        (dHom v) (dHom v) :=
    d.toNormalChartData.hess_lower k hcomplete hconn x
      (d.toNormalChartData.chartRadiusAt k x / 4) ⟨le_rfl, d.toNormalChartData.quarter_radius_le k x⟩
      (ρ := ρ) hq he hf happrox mb CB hw v

theorem hess_sixth
    {q eta : NNReal} {δ ρ : Real}
    {e : OpenPartialHomeomorph (E × E) (E × E)}
    (hq : 0 < q)
    (he : IsNormalDiag (I := I) (X.obj k) hcomplete hconn
      x q δ e (c := d.chart k x))
    (hf : NormalDiagFence (I := I) (X.obj k) x q e
      (c := d.chart k x))
    (happrox : ApproximatesLinearOn (e.symm : E × E → E × E)
      ((PhaseFlow.freeDiagCLE (E := E)).symm :
        (E × E) →L[Real] (E × E)) e.target eta)
    (heta : eta < (1 / 24 : NNReal))
    (mb : d.toNormalChartData.BoundsAt k x)
    (CB : Real)
    (hqAcc : 3 * CB * (2 * (q : Real)) ^ 2 ≤
      (2 / 3 : Real) * (q : Real))
    {z xi : E} (hw : (z, xi) ∈ e.target) (v : E) :
    withCompleteChart E H I (X.obj k) hcomplete hconn in
    letI : MetricSpace (X.obj k).M :=
      HopfRinow.riemMetricSpace (I := I) (M := (X.obj k).M)
    let c := d.chart k x
    z ∈ Metric.ball (0 : E) (c.radius / 4) →
    (hmb : mb.radius = (d.chart k x).radius / 4) →
    (hCB : mb.C 1 ≤ CB) →
    0 < ρ →
    2 * ρ < (q : Real) →
    ρ ≤ c.radius / 4 →
    max (riemannianEDist I x (c.hom z))
        (riemannianEDist I x (c.hom xi)) <
      ENNReal.ofReal (ρ / 2) →
    let dHom := mfderiv 𝓘(Real, E) I c.hom z
    (1 / 6 : Real) * c.metric (X.obj k).metric z v v ≤
      hessFun (I := I) (X.obj k).metric
        (CenterOfMass.halfSqDist (c.hom xi)) (c.hom z)
        (dHom v) (dHom v) :=
    d.toNormalChartData.hess_sixth k hcomplete hconn x
      (d.toNormalChartData.chartRadiusAt k x / 4) ⟨le_rfl, d.toNormalChartData.quarter_radius_le k x⟩
      (ρ := ρ) hq he hf happrox heta mb CB hqAcc hw v

theorem hess_pos
    {q eta : NNReal} {δ ρ : Real}
    {e : OpenPartialHomeomorph (E × E) (E × E)}
    (hq : 0 < q)
    (he : IsNormalDiag (I := I) (X.obj k) hcomplete hconn
      x q δ e (c := d.chart k x))
    (hf : NormalDiagFence (I := I) (X.obj k) x q e
      (c := d.chart k x))
    (happrox : ApproximatesLinearOn (e.symm : E × E → E × E)
      ((PhaseFlow.freeDiagCLE (E := E)).symm :
        (E × E) →L[Real] (E × E)) e.target eta)
    (heta : eta < (1 / 24 : NNReal))
    (mb : d.toNormalChartData.BoundsAt k x)
    (CB : Real)
    (hqAcc : 3 * CB * (2 * (q : Real)) ^ 2 ≤
      (2 / 3 : Real) * (q : Real)) :
    withCompleteChart E H I (X.obj k) hcomplete hconn in
    letI : MetricSpace (X.obj k).M :=
      HopfRinow.riemMetricSpace (I := I) (M := (X.obj k).M)
    let c := d.chart k x
    (hmb : mb.radius = (d.chart k x).radius / 4) →
    (hCB : mb.C 1 ≤ CB) →
    ρ ≤ c.radius / 4 →
    0 < ρ →
    2 * ρ < (q : Real) →
    ∀ {y pt : (X.obj k).M},
      max (riemannianEDist I x y) (riemannianEDist I x pt) <
          ENNReal.ofReal (ρ / 2) →
      ∀ {v : TangentSpace I y}, v ≠ 0 →
        0 < hessFun (I := I) (X.obj k).metric
          (CenterOfMass.halfSqDist pt) y v v :=
    d.toNormalChartData.hess_pos k hcomplete hconn x
      (d.toNormalChartData.chartRadiusAt k x / 4) ⟨le_rfl, d.toNormalChartData.quarter_radius_le k x⟩
      (ρ := ρ) hq he hf happrox heta mb CB hqAcc

omit [CompleteSpace E] in
theorem center_of_mass_normal_coordinate_equation
    {q : NNReal} {δ ρ : Real}
    {e : OpenPartialHomeomorph (E × E) (E × E)}
    (hq : 0 < q)
    (he : IsNormalDiag (I := I) (X.obj k) hcomplete hconn
      x q δ e (c := d.chart k x))
    (hf : NormalDiagFence (I := I) (X.obj k) x q e
      (c := d.chart k x))
    (mb : d.toNormalChartData.BoundsAt k x)
    {ι : Type} [Fintype ι] (mu : ι → Real)
    (points : ι → (X.obj k).M)
    (join : (X.obj k).M → (X.obj k).M → Real → (X.obj k).M)
    (p : (X.obj k).M) (r : Real) :
    withCompleteChart E H I (X.obj k) hcomplete hconn in
    letI : MetricSpace (X.obj k).M :=
      HopfRinow.riemMetricSpace (I := I) (M := (X.obj k).M)
    ∀ h : CenterOfMassConditions (I := I) (X.obj k).metric mu points join p r,
      (hmb : mb.radius = (d.chart k x).radius / 4) →
      0 < ρ →
      2 * ρ < (q : Real) →
      ρ ≤ (d.chart k x).radius / 4 →
      let y := centerOfMass (I := I) (X.obj k).metric mu points join p r h
      (∀ i, max (riemannianEDist I x y)
          (riemannianEDist I x (points i)) < ENNReal.ofReal (ρ / 2)) →
      let c := d.chart k x
      let B := IsNormalDiag.toBranch
        (I := I) (X.obj k) hcomplete hconn x hq he
      let z := c.inv y
      let xi : ι → E := fun i => c.inv (points i)
      y ∈ c.restrictBall.target ∧
        z ∈ Metric.ball (0 : E) c.radius ∧
        (∀ i, xi i ∈ Metric.ball (0 : E) c.radius) ∧
        (∀ i, (z, xi i) ∈ e.target) ∧
        (∀ i, (c.hom z, c.hom (xi i)) ∈ B.chartCoordinateDomain c) ∧
        chartCenterOfMassEquation (I := I) (X.obj k).metric
          (normal_enorm (I := I) (X.obj k)) x c B z (mu, xi) = 0 :=
    d.toNormalChartData.center_of_mass_normal_coordinate_equation k hcomplete hconn x
      (d.toNormalChartData.chartRadiusAt k x / 4) ⟨le_rfl, d.toNormalChartData.quarter_radius_le k x⟩
      (ρ := ρ) hq he hf mb mu points join p r

theorem center_of_mass_satisfies_normal_coordinate_equation
    {q : NNReal} {δ ρ : Real}
    {e : OpenPartialHomeomorph (E × E) (E × E)}
    (hq : 0 < q)
    (he : IsNormalDiag (I := I) (X.obj k) hcomplete hconn
      x q δ e (c := d.chart k x))
    (hf : NormalDiagFence (I := I) (X.obj k) x q e
      (c := d.chart k x))
    {eta : NNReal}
    (happrox : ApproximatesLinearOn (e.symm : E × E → E × E)
      ((PhaseFlow.freeDiagCLE (E := E)).symm :
        (E × E) →L[Real] (E × E)) e.target eta)
    (heta : eta < 1)
    (mb : d.toNormalChartData.BoundsAt k x)
    {ι : Type} [Fintype ι] (mu : ι → Real)
    (points : ι → (X.obj k).M)
    (join : (X.obj k).M → (X.obj k).M → Real → (X.obj k).M)
    (p : (X.obj k).M) (r : Real)
    (hsum : ∑ i, mu i = 1) :
    withCompleteChart E H I (X.obj k) hcomplete hconn in
    letI : MetricSpace (X.obj k).M :=
      HopfRinow.riemMetricSpace (I := I) (M := (X.obj k).M)
    ∀ h : CenterOfMassConditions (I := I) (X.obj k).metric mu points join p r,
      (hmb : mb.radius = (d.chart k x).radius / 4) →
      0 < ρ →
      2 * ρ < (q : Real) →
      ρ ≤ (d.chart k x).radius / 4 →
      let y := centerOfMass (I := I) (X.obj k).metric mu points join p r h
      (∀ i, max (riemannianEDist I x y)
          (riemannianEDist I x (points i)) < ENNReal.ofReal (ρ / 2)) →
      let c := d.chart k x
      let B := IsNormalDiag.toBranch
        (I := I) (X.obj k) hcomplete hconn x hq he
      let z := c.inv y
      let xi : ι → E := fun i => c.inv (points i)
      y ∈ c.restrictBall.target ∧
        HasCenterOfMassChartSolution (I := I) (X.obj k).metric
          (normal_enorm (I := I) (X.obj k)) x c B z (mu, xi) :=
    d.toNormalChartData.center_of_mass_satisfies_normal_coordinate_equation k hcomplete hconn x
      (d.toNormalChartData.chartRadiusAt k x / 4) ⟨le_rfl, d.toNormalChartData.quarter_radius_le k x⟩
      (ρ := ρ) hq he hf happrox heta mb mu points join p r hsum

end SeqBallNormalChartData

end CheegerGromovCompactness
end DifferentialGeometry
