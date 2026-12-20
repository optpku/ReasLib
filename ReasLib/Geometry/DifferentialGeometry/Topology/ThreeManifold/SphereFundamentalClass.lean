/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.ChartPointPushing
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.FundamentalClassExistenceReduction

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

open DifferentialGeometry.Topology

theorem exists_unique_fundamentalClass_sphereThree
    (o : TangentOrientationSection SphereThree) :
    ∃! z : IntegralHomology SphereThree 3, ∀ x : SphereThree,
      absoluteToRelative SphereThree ({x}ᶜ) 3 z = localOrientationClass o x :=
  exists_unique_fundamentalClass_sphereThree_of_localClassTransport o
    (localClassTransport_of_preconnectedSpace o)

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
