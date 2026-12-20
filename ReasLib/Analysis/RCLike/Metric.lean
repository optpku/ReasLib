/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.RCLike.Basic
import Mathlib.Tactic.Linarith

/-!
# Real points in closed balls over `RCLike` fields

If a real point belongs to a closed ball centered at `z` with radius `r`,
it lies in the interval from `re z - r` to `re z + r`. This follows from
the bound on the absolute value of the real part by the norm and gives
an interval estimate for real eigenvalues in Gershgorin disks.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*,
  Chapter 1, Section 1.2.
-/

public section

namespace RCLike

variable {𝕜 : Type*} [RCLike 𝕜]

/-- A real point in a closed ball over an `RCLike` field lies between the real part of the
center minus the radius and the real part of the center plus the radius. -/
lemma bounds_of_real_mem_closedBall
    {z : 𝕜} {x r : ℝ} (hx : (x : 𝕜) ∈ Metric.closedBall z r) :
    RCLike.re z - r ≤ x ∧ x ≤ RCLike.re z + r := by
  -- Convert the closed-ball membership into a norm inequality on `x - z`.
  have hnorm : ‖(x : 𝕜) - z‖ ≤ r := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hx
  -- The real part is controlled by the norm, so the ball yields the desired interval bounds.
  have habs : |x - RCLike.re z| ≤ r := by
    calc
      |x - RCLike.re z| = |RCLike.re ((x : 𝕜) - z)| := by simp
      _ ≤ ‖(x : 𝕜) - z‖ := RCLike.abs_re_le_norm _
      _ ≤ r := hnorm
  constructor
  · have hleft := (abs_le.mp habs).1
    linarith
  · have hright := (abs_le.mp habs).2
    linarith

end RCLike
