/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.UnitCylinderMetric
import ReasLib.Geometry.DifferentialGeometry.Geometry.Metric.Sphere.Round.Distance
import ReasLib.Geometry.DifferentialGeometry.Geometry.Metric.Sphere.Round.Intrinsic
import ReasLib.Geometry.DifferentialGeometry.Geometry.Exponential.MinimizingGeodesic
import ReasLib.Geometry.DifferentialGeometry.Geometry.Comparison.DistanceHessianLocal
import Mathlib.Analysis.Normed.Module.Connected

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open scoped Manifold ContDiff _root_.Topology ENNReal RealInnerProductSpace

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

private local instance antipodalSphereDimension :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

theorem sphere2_antipodal_riemannianEDist_lower (p : SpatialNeckSphere) :
    ENNReal.ofReal Real.pi ≤ riemannianEDistOf (I := 𝓡 2)
      (roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)) p (-p) := by
  exact (riemannianEDistOf_roundMetric_antipodal (n := 2) le_rfl p).ge

theorem sphere2_antipodal_length_lower {γ : ℝ → SpatialNeckSphere} {a b : ℝ}
    (hab : a ≤ b) (hγ : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 2) 1 γ (Icc a b))
    (hanti : γ b = -γ a) :
    ENNReal.ofReal Real.pi ≤ metricPathELength (I := 𝓡 2)
      (roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)) γ a b := by
  let g := roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)
  let _ : RiemannianBundle (fun q : SpatialNeckSphere => TangentSpace (𝓡 2) q) :=
    ⟨g.toRiemannianMetric⟩
  have hdist : riemannianEDistOf (I := 𝓡 2) g (γ a) (γ b) ≤
      metricPathELength (I := 𝓡 2) g γ a b :=
    Manifold.riemannianEDist_le_pathELength hγ rfl rfl hab
  have hend := congrArg (fun q => riemannianEDistOf (I := 𝓡 2) g (γ a) q) hanti
  exact ((sphere2_antipodal_riemannianEDist_lower (γ a)).trans_eq hend.symm).trans hdist

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
