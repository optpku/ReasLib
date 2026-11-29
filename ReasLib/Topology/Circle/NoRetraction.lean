module

public import ReasLib.Topology.Circle.ClosedUnitDisk
import ReasLib.AlgebraicTopology.FundamentalGroup
import ReasLib.Topology.Circle.StandardLoopClass

public section

open scoped ContinuousMap

namespace Circle

/-- There is no continuous retraction from the closed unit disk onto its boundary circle.
Such a retraction would factor the identity on the infinite fundamental group of the circle
at `1` through the trivial fundamental group of the disk at the corresponding point. -/
theorem closedUnitDisk_no_retraction :
    ¬ ∃ r : C(Metric.closedBall (0 : ℂ) 1, Circle),
      r.comp toClosedUnitDisk = ContinuousMap.id Circle := by
  rintro ⟨r, hret⟩
  have hsub := fundamentalGroupClosedBallSubsingleton (0 : ℂ) 1 zero_le_one
    (toClosedUnitDisk 1)
  exact not_subsingleton (FundamentalGroup Circle (1 : Circle))
    (FundamentalGroup.subsingleton_of_retraction toClosedUnitDisk 1 r hret hsub)

end Circle
