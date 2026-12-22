/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Topology.PiecewiseLinear.IsPLHomeomorphIntoMonoOfIsPLCellOn
import ReasLib.Geometry.DifferentialGeometry.Topology.PiecewiseLinear.CompactEmbeddingApproximation
import ReasLib.Geometry.DifferentialGeometry.Topology.PiecewiseLinear.InwardPushStages
import ReasLib.Geometry.DifferentialGeometry.Topology.PiecewiseLinear.PLCellOnBoundary

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsPLHomeomorphInto.mono_of_model_cell
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {u : EuclideanSpace ℝ (Fin 3) → M} {P S B : Set (EuclideanSpace ℝ (Fin 3))}
    (hu : IsPLHomeomorphInto 3 u P) {d : ℕ} (hS : IsPLCellOn d S B) (hSP : S ⊆ P) :
    IsPLHomeomorphInto 3 u S := by
  have hpoly : IsPolyhedron S := by
    obtain ⟨Q, r, v, hr, hv, rfl, -⟩ := hS
    exact (IsPLBall.isPolyhedron ⟨r, hr⟩).image_of_isPiecewiseAffineOn
      (isPLOn_iff_isPiecewiseAffineOn.mp hv.isPLOn) hv.injOn
  exact (hu.isPLOn.mono_of_isPolyhedron hpoly hSP).isPLHomeomorphInto_of_isCompact
    hS.isCompact (hu.injOn.mono hSP)

end DifferentialGeometry.Topology.PiecewiseLinear
