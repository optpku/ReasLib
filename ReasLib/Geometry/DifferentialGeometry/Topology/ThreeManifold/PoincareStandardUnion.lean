/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Topology.Manifold.DisjointUnionComponent
import ReasLib.Geometry.DifferentialGeometry.Topology.ThreeManifold.PoincareStandardOriented

set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.Topology
universe u
variable {ι : Type u} [Fintype ι] (M : ι → ClosedOrientedManifold.{u} 3)

theorem componentwise_isOrientedStandardConnectedSum_closedOrientedUnion
    (hM : ∀ i, ∀ C : ConnectedComponents (M i).Carrier,
      isOrientedStandardConnectedSum ((M i).component C).toClosedOrientedManifold)
    (C : ConnectedComponents (closedOrientedUnion M).Carrier) :
    isOrientedStandardConnectedSum ((closedOrientedUnion M).component C).toClosedOrientedManifold := by
  obtain ⟨⟨i, x⟩, rfl⟩ := ConnectedComponents.surjective_coe C
  exact isOrientedStandardConnectedSum_of_orientedDiffeomorph
    (closedOrientedUnionComponent M i x).symm (hM i (ConnectedComponents.mk x))

end DifferentialGeometry.Topology
