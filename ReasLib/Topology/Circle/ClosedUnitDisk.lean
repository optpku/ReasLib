/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.UnitInterval

/-!
# The boundary of the closed unit disk

`Circle.toClosedUnitDisk` includes the complex unit circle into the closed unit disk
as a continuous map. Any retraction along this inclusion fixes every boundary point.
Multiplying a boundary point by a real parameter in `[0, 1]` gives a point in the disk.

## References

* J. Peter May, *A Concise Course in Algebraic Topology*, Chapter 1, Section 6.
-/

@[expose] public section

noncomputable section

open Metric
open scoped ContinuousMap unitInterval

namespace Circle

/-- Every point of the unit circle lies in the closed unit disk of `ℂ`, since its norm is one. -/
theorem mem_closedUnitDisk (z : Circle) : (z : ℂ) ∈ closedBall (0 : ℂ) 1 := by
  change dist (z : ℂ) 0 ≤ 1
  simp [Circle.norm_coe z]

/-- The continuous boundary inclusion of the unit circle into the closed unit disk. -/
def toClosedUnitDisk : C(Circle, closedBall (0 : ℂ) 1) where
  toFun z := ⟨z, mem_closedUnitDisk z⟩
  continuous_toFun := continuous_subtype_val.subtype_mk mem_closedUnitDisk

/-- The boundary inclusion preserves the underlying complex coordinate. -/
@[simp] theorem toClosedUnitDisk_apply (z : Circle) : ((toClosedUnitDisk z : _) : ℂ) = z :=
  rfl

/-- A retraction of the closed unit disk onto its boundary fixes each boundary point. -/
theorem retraction_apply_eq (z : Circle) (r : C(closedBall (0 : ℂ) 1, Circle))
    (hret : r.comp toClosedUnitDisk = ContinuousMap.id Circle) :
    r (toClosedUnitDisk z) = z :=
  ContinuousMap.congr_fun hret z

/-- Scaling a point of the unit circle by a parameter in `[0, 1]` stays in the closed unit disk. -/
theorem unitInterval_mul_mem_closedUnitDisk (t : I) (x : Circle) :
    (((t : ℝ) : ℂ) * (x : ℂ)) ∈ closedBall (0 : ℂ) 1 := by
  change dist (((t : ℝ) : ℂ) * (x : ℂ)) 0 ≤ 1
  rw [dist_eq_norm]
  simp only [sub_zero, norm_mul, Complex.norm_of_nonneg t.2.1, Circle.norm_coe, mul_one]
  exact t.2.2

end Circle
