/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.External.CanonicalTopology.Topology.LoopSpace.SpanningDisk

noncomputable section

namespace DifferentialGeometry.Topology

theorem diskTrace_comp_of_map_boundary {M : Type*} [TopologicalSpace M]
    (u : C(closedDisk, M)) (φ : C(closedDisk, closedDisk)) (δ : C(loopCircle, loopCircle))
    (hboundary : ∀ θ, φ (diskBoundary θ) = diskBoundary (δ θ)) :
    diskTrace (u.comp φ) = (diskTrace u).comp δ := by
  ext θ
  exact congrArg u (hboundary θ)

end DifferentialGeometry.Topology

end
