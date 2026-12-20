/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Topology.Circle.ClosedUnitDisk
import ReasLib.AlgebraicTopology.FundamentalGroup
import ReasLib.Topology.Circle.StandardLoopClass

/-!
# The disk does not retract onto its boundary

The inclusion of the unit circle into the closed complex unit disk has no continuous
left inverse. A retraction would make the identity on the circle's fundamental group
factor through the trivial fundamental group of the disk. The circle's fundamental
group is infinite, so such a factorization is impossible.

## References

* J. Peter May, *A Concise Course in Algebraic Topology*, Chapter 1, Section 6.
-/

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
