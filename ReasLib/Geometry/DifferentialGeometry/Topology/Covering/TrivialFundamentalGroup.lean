/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Topology.FundamentalGroup.SimplyConnected

namespace DifferentialGeometry.Topology

theorem simplyConnectedSpace_of_subsingleton_fundamentalGroup
    {X : Type*} [TopologicalSpace X] [PathConnectedSpace X] (x₀ : X)
    [Subsingleton (FundamentalGroup X x₀)] : SimplyConnectedSpace X :=
  (simplyConnectedSpace_iff_fundamentalGroup_eq_one x₀).mpr
    (fun g => Subsingleton.elim g 1)

end DifferentialGeometry.Topology
