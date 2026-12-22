/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.ControlledExtinctionAssembly
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.SphereDiffeomorphismIsotopyConnected
import ReasLib.Geometry.DifferentialGeometry.Topology.ThreeManifold.ConnectedSum.FiniteLaws
import ReasLib.Geometry.DifferentialGeometry.Topology.ThreeManifold.CutCapDecompositionAssembly
import ReasLib.Geometry.DifferentialGeometry.Topology.ThreeManifold.Surgery.CutCap.Incidence

set_option autoImplicit false

noncomputable section

open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

theorem incidenceConnected_of_finiteSurgeryHistory
    (H : DifferentialGeometry.PDE.RicciFlow.Surgery.FiniteSurgeryHistory.{u})
    (i : Fin H.eventCount) (C : ConnectedComponents (H.stage i.castSucc).Carrier) :
    ((H.cutCapTrace.transition i).cutIncidenceGraph C).Connected :=
  DifferentialGeometry.Topology.FiniteCutCapTrace.cutIncidenceGraph_connected H.cutCapTrace i C

theorem componentConnectedSumDecomposition_iff_localReconstruction
    (H : DifferentialGeometry.PDE.RicciFlow.Surgery.FiniteSurgeryHistory.{u}) :
    (∀ i : Fin H.eventCount,
        (H.cutCapTrace.transition i).componentConnectedSumDecomposition) ↔
      ∀ i : Fin H.eventCount, (H.cutCapTrace.transition i).localReconstruction :=
  H.cutCapTrace.componentConnectedSumDecomposition_iff_localReconstruction

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
