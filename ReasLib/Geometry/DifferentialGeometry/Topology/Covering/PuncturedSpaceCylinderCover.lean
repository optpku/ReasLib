/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Topology.Covering.Basic
import ReasLib.Geometry.DifferentialGeometry.Topology.Covering.CylindricalModel

noncomputable section
open Set Metric Manifold Bundle
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology

theorem nonempty_smoothCylinderCover_puncturedSpace :
    Nonempty (smoothCylinderCover
      (DifferentialGeometry.Topology.Manifold.puncturedSpace (EuclideanSpace ℝ (Fin 3)))) := by
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  let D := DifferentialGeometry.Topology.Manifold.sphereProdRealDiffeomorphPunctured
    (E := EuclideanSpace ℝ (Fin 3)) (n := 2) sphereTwoNorth
  refine ⟨{ projection := D.toFun
            isCoveringMap := D.toHomeomorph.isCoveringMap
            surjective := D.surjective
            isLocalDiffeomorph := D.isLocalDiffeomorph
            deckModel := cylinderDeckModel.trivial
            fiber_iff := ?_ }⟩
  intro q r
  exact ⟨fun h => D.injective h, fun h => congrArg D h⟩

end DifferentialGeometry.Topology

end
