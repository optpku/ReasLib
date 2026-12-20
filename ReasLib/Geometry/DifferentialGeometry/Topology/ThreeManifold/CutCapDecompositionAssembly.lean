/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Topology.ThreeManifold.CutCapIncidenceCycleRank
import ReasLib.Geometry.DifferentialGeometry.Topology.ThreeManifold.PoincareStandardSumClosure

set_option autoImplicit false

noncomputable section

open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology

universe u

namespace FiniteCutCapTrace

variable (T : FiniteCutCapTrace.{u})

theorem componentConnectedSumDecomposition_iff_localReconstruction :
    (∀ i : Fin T.eventCount, (T.transition i).componentConnectedSumDecomposition) ↔
      ∀ i : Fin T.eventCount, (T.transition i).localReconstruction :=
  forall_congr' fun i => ((T.transition i).localReconstruction_iff_componentConnectedSumDecomposition).symm


end FiniteCutCapTrace

end DifferentialGeometry.Topology
