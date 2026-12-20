/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.LoopClass
import ReasLib.Geometry.DifferentialGeometry.Topology.Homology.LowDegreeHurewiczNonvacuity
import ReasLib.Geometry.DifferentialGeometry.Topology.ThreeManifold.StandardSphere

noncomputable section

universe u

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

theorem subsingleton_integralHomology_two_standardThreeSphereLift :
    Subsingleton
      (IntegralHomology DifferentialGeometry.Topology.standardThreeSphereLift.{u}.Carrier 2) :=
  DifferentialGeometry.Topology.subsingleton_integralSingularHomology_two_liftedHomotopySphere_two.{u}

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
