/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Topology.Circle.ClosedUnitDisk
import ReasLib.Topology.Circle.DiskRetraction
import ReasLib.Topology.Circle.NoRetraction

/-!
# Brouwer's fixed point theorem for the closed unit disk

Every continuous self-map of the closed complex unit disk has a fixed point.
If such a map had no fixed point, it would give a continuous retraction of the
disk onto its boundary circle, contradicting the no-retraction theorem.
-/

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
