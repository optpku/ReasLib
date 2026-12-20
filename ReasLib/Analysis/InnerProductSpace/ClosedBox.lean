/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Order.Interval.Set.Defs

/-!
# Closed coordinate boxes

`EuclideanSpace.closedBox` consists of the real Euclidean vectors whose coordinates
lie between the corresponding lower and upper bounds. `EuclideanSpace.zeroOneBox`
specializes this construction to `[0, 1]^n`. Membership is tested coordinatewise,
and the origin lies in the unit box.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course*, Chapter 1.
* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*, Chapter 11.
-/

@[expose] public section

noncomputable section

namespace EuclideanSpace

variable {ι : Type*}

/-- The closed coordinate box with lower bounds `lower` and upper bounds `upper`. -/
def closedBox (lower upper : EuclideanSpace ℝ ι) : Set (EuclideanSpace ℝ ι) :=
  {x | ∀ i, lower i ≤ x i ∧ x i ≤ upper i}

/-- A vector is in the closed box exactly when each coordinate satisfies both bounds. -/
theorem mem_closedBox_iff (lower upper x : EuclideanSpace ℝ ι) :
    x ∈ closedBox lower upper ↔ ∀ i, lower i ≤ x i ∧ x i ≤ upper i := Iff.rfl

/-- The closed box `[0,1]^n` in real Euclidean space consists of vectors whose coordinates
all lie between zero and one. -/
abbrev zeroOneBox (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  closedBox 0 (WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ)))

/-- A vector belongs to `zeroOneBox n` exactly when each coordinate lies in `Set.Icc 0 1`. -/
@[simp] theorem mem_zeroOneBox_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ zeroOneBox n ↔ ∀ i : Fin n, x i ∈ Set.Icc (0 : ℝ) 1 :=
  Iff.rfl

/-- The origin belongs to the closed box `[0,1]^n`. -/
theorem zeroOneBox_zero_mem (n : ℕ) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ zeroOneBox n := by
  apply mem_zeroOneBox_iff.mpr
  intro i
  simp [Set.mem_Icc]

end EuclideanSpace
