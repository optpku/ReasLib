module

public import Mathlib.Topology.EMetricSpace.Weak

public section

namespace EReal

/-- The standard extended distance `edist` on `EReal` defines a pseudo emetric space
whose induced uniformity supports uniform convergence of `EReal`-valued functionals. -/
noncomputable instance instPseudoEMetricSpace : PseudoEMetricSpace EReal :=
  let weak := instWeakEMetricSpaceEReal.toWeakPseudoEMetricSpace
  PseudoEMetricSpace.ofEDist weak.toEDist.edist weak.edist_self weak.edist_comm weak.edist_triangle

end EReal
