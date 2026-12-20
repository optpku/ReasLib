/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Topology.PiecewiseLinear.PLCellOnBoundary
import ReasLib.Geometry.DifferentialGeometry.Topology.PiecewiseLinear.PLBallSphere

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsPLCellOn.isConnected_boundary {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ} {S B : Set M}
    (h : IsPLCellOn (n + 2) S B) : IsConnected B := by
  obtain ⟨P, r, u, hr, hu, -, rfl⟩ := h
  have hsub : r '' stdSimplexBoundary (n + 2) ⊆ P := by
    rintro _ ⟨z, hz, rfl⟩
    exact hr.bijOn.mapsTo hz.1
  exact (hr.isPLSphere_image_stdSimplexBoundary (n := n + 1)).isConnected.image u
    (hu.continuousOn.mono hsub)

end DifferentialGeometry.Topology.PiecewiseLinear
