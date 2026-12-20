/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Topology.LoopSpace.Family



noncomputable section

namespace DifferentialGeometry.Topology


def familySphereBasepoint : familySphere :=
  ⟨EuclideanSpace.single (0 : Fin 3) 1, by simp⟩

instance familySphere_nonempty : Nonempty familySphere := ⟨familySphereBasepoint⟩

end DifferentialGeometry.Topology
