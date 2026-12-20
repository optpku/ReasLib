/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Topology.ThreeManifold.Model
import ReasLib.Geometry.DifferentialGeometry.Topology.Homotopy.FreeHomotopyClass
import ReasLib.Geometry.DifferentialGeometry.Topology.LoopSpace.FreeAdjunction

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

abbrev Circle := DifferentialGeometry.Topology.loopCircle

abbrev SphereFamily (Q : Type*) [TopologicalSpace Q] :=
  C(Sphere 2, DifferentialGeometry.Topology.freeLoop Q)

abbrev ContractibleSphereFamily (Q : Type*) [TopologicalSpace Q] :=
  C(Sphere 2, DifferentialGeometry.Topology.contractibleLoop Q)

abbrev FreeSphereClass (Q : Type*) [TopologicalSpace Q] :=
  DifferentialGeometry.Topology.FreeHomotopyClass (Sphere 2) (DifferentialGeometry.Topology.freeLoop Q)

abbrev FreeContractibleSphereClass (Q : Type*) [TopologicalSpace Q] :=
  DifferentialGeometry.Topology.FreeHomotopyClass (Sphere 2) (DifferentialGeometry.Topology.contractibleLoop Q)

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
