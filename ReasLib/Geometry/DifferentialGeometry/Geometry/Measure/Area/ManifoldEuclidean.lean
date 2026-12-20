/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Measure.Area.Manifold
import ReasLib.Geometry.DifferentialGeometry.Geometry.Metric.Euclidean

noncomputable section

open Bundle Manifold DifferentialGeometry MeasureTheory
open DifferentialGeometry.Topology
open scoped Bundle Manifold ContDiff

namespace DifferentialGeometry.Geometry

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem riemannianAreaDensity_standardEuclideanMetric (u : ℂ → F) (z : ℂ) :
    riemannianAreaDensity (DifferentialGeometry.euclideanMetric (E := F)) u z = euclideanAreaDensity u z := by
  simp only [riemannianAreaDensity, mfderiv_eq_fderiv]
  rfl

theorem riemannianArea_standardEuclideanMetric (u : ℂ → F) (s : Set ℂ) :
    riemannianArea (DifferentialGeometry.euclideanMetric (E := F)) u s = euclideanArea u s := by
  simp only [riemannianArea, riemannianAreaDensity_standardEuclideanMetric, euclideanArea]

theorem riemannianDiskArea_standardEuclideanMetric (u : closedDisk → F) :
    riemannianDiskArea (DifferentialGeometry.euclideanMetric (E := F)) u = euclideanDiskArea u :=
  riemannianArea_standardEuclideanMetric _ _

end DifferentialGeometry.Geometry
