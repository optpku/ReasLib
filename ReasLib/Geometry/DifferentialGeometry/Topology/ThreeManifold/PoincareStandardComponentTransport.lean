/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Topology.Manifold.ComponentDiffeomorph
import ReasLib.Geometry.DifferentialGeometry.Topology.ThreeManifold.PoincareStandard

set_option autoImplicit false
noncomputable section
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.ClosedOrientedManifold

universe u
variable {M N : ClosedOrientedManifold.{u} 3}

theorem componentwise_isStandardConnectedSum_iff_of_diffeomorph
    (e : M.Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ N.Carrier) :
    (∀ C : ConnectedComponents M.Carrier, isStandardConnectedSum (M.component C).Carrier) ↔
      ∀ C : ConnectedComponents N.Carrier, isStandardConnectedSum (N.component C).Carrier := by
  constructor
  · intro h C
    exact isStandardConnectedSum_of_diffeomorph (diffeomorphComponent e.symm C) (h _)
  · intro h C
    exact isStandardConnectedSum_of_diffeomorph (diffeomorphComponent e C) (h _)

end DifferentialGeometry.Topology.ClosedOrientedManifold
