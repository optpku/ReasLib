/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Geometry.Manifold.Instances.Sphere

noncomputable section

open scoped Manifold

/-- The parameter interval for the spherical tube in the cut-and-cap construction. -/
protected theorem DifferentialGeometry.Topology.tubeIntervalFact : Fact ((-2 : ℝ) < 2) :=
  ⟨by norm_num⟩

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

abbrev Sphere (n : ℕ) := Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1

/-- The unit sphere in three-dimensional Euclidean space is connected. -/
theorem sphere_connectedSpace : ConnectedSpace (Sphere 2) :=
  isConnected_iff_connectedSpace.mp
    (isConnected_sphere (E := EuclideanSpace ℝ (Fin 3))
      (by rw [← Module.finrank_eq_rank]; norm_num) 0 zero_le_one)

abbrev ThreeSpace := EuclideanSpace ℝ (Fin 3)

theorem finrank_threeSpace_eq_three : Module.finrank ℝ ThreeSpace = 3 := by simp

abbrev ThreeModel := 𝓘(ℝ, ThreeSpace)

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
