module

public import ReasLib.Topology.Circle.ClosedUnitDisk
import ReasLib.Topology.Circle.DiskRetraction
import ReasLib.Topology.Circle.NoRetraction

public section

open Metric
open scoped ContinuousMap

namespace Circle

/-- Every continuous self-map of the closed complex unit disk has a fixed point.
A fixed-point-free map would give a continuous retraction of the disk onto its boundary circle. -/
theorem exists_fixed_point_closedUnitDisk
    (f : C(closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 1)) :
    ∃ x : closedBall (0 : ℂ) 1, Function.IsFixedPt f x := by
  by_contra hf
  have hf' : ∀ x : closedBall (0 : ℂ) 1, f x ≠ x := by
    simpa [Function.IsFixedPt] using hf
  exact Circle.closedUnitDisk_no_retraction
    ⟨Circle.diskRetractionOfNoFixedPoints f hf',
      Circle.diskRetractionOfNoFixedPoints_comp_toClosedUnitDisk f hf'⟩

end Circle
