/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Field.Basic

/-!
# The octahedral intersection cut from coordinate splits

Each coordinate split contributes a unit lower bound with ray coefficients
twice the absolute value of that coordinate. Adding the split inequalities
and dividing by the positive dimension `p` yields the octahedral
intersection cut. Its coefficient on a ray is `2 / p` times the sum of
the absolute values of the ray coordinates.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 6.5.
-/

public section

open scoped BigOperators

namespace ReasLib.Optimization.IntegerProgramming

variable {p k : ℕ}

/-- Summing the coordinate split inequalities with right-hand side one gives a lower bound
of `p` on the weighted ray sum with coefficients `2 * ∑ i, |rays j i|`. -/
lemma coordinate_splits_total_lower_bound
    (rays : Fin k → Fin p → ℝ)
    (y : Fin k → ℝ)
    (hsplit :
      ∀ i : Fin p, 1 ≤ ∑ j : Fin k, ((2 : ℝ) * |rays j i|) * y j) :
    (p : ℝ) ≤ ∑ j : Fin k, ((2 : ℝ) * ∑ i : Fin p, |rays j i|) * y j := by
  -- Add the `p` split inequalities and commute the two finite sums.
  calc
    (p : ℝ) = ∑ i : Fin p, (1 : ℝ) := by
      simp
    _ ≤ ∑ i : Fin p, ∑ j : Fin k, ((2 : ℝ) * |rays j i|) * y j := by
      exact Finset.sum_le_sum fun i _ ↦ hsplit i
    _ = ∑ j : Fin k, ∑ i : Fin p, ((2 : ℝ) * |rays j i|) * y j := by
      rw [Finset.sum_comm]
    _ = ∑ j : Fin k, ((2 : ℝ) * ∑ i : Fin p, |rays j i|) * y j := by
      refine Finset.sum_congr rfl ?_
      intro j hj
      calc
        ∑ i : Fin p, ((2 : ℝ) * |rays j i|) * y j
            = (∑ i : Fin p, (2 : ℝ) * |rays j i|) * y j := by
                rw [Finset.sum_mul]
        _ = ((2 : ℝ) * ∑ i : Fin p, |rays j i|) * y j := by
              rw [Finset.mul_sum]

/-- In positive dimension `p`, the coordinate split inequalities with right-hand side one
imply the octahedral intersection cut with ray coefficients `(2 / p) * ∑ i, |rays j i|`. -/
theorem octahedral_cut_of_coordinate_splits
    (hp : 0 < p)
    (rays : Fin k → Fin p → ℝ)
    (y : Fin k → ℝ)
    (hsplit :
      ∀ i : Fin p, 1 ≤ ∑ j : Fin k, ((2 : ℝ) * |rays j i|) * y j) :
    1 ≤ ∑ j : Fin k, ((2 / (p : ℝ)) * ∑ i : Fin p, |rays j i|) * y j := by
  have hp_pos : 0 < (p : ℝ) := Nat.cast_pos.mpr hp
  have htotal : (p : ℝ) ≤ ∑ j : Fin k, ((2 : ℝ) * ∑ i : Fin p, |rays j i|) * y j := by
    exact ReasLib.Optimization.IntegerProgramming.coordinate_splits_total_lower_bound
      rays y hsplit
  have hnormalized :
      1 ≤ (∑ j : Fin k, ((2 : ℝ) * ∑ i : Fin p, |rays j i|) * y j) * (p : ℝ)⁻¹ := by
    -- Divide the summed inequality by the positive scalar `p`.
    rw [le_mul_inv_iff₀ hp_pos]
    simpa using htotal
  calc
    1 ≤ (∑ j : Fin k, ((2 : ℝ) * ∑ i : Fin p, |rays j i|) * y j) * (p : ℝ)⁻¹ := hnormalized
    _ = ∑ j : Fin k, ((2 / (p : ℝ)) * ∑ i : Fin p, |rays j i|) * y j := by
      -- Push the scalar `(p : ℝ)⁻¹` through the sum and rewrite each coefficient.
      calc
        (∑ j : Fin k, ((2 : ℝ) * ∑ i : Fin p, |rays j i|) * y j) * (p : ℝ)⁻¹
            = ∑ j : Fin k, (((2 : ℝ) * ∑ i : Fin p, |rays j i|) * y j) * (p : ℝ)⁻¹ := by
                rw [Finset.sum_mul]
        _ = ∑ j : Fin k, ((2 / (p : ℝ)) * ∑ i : Fin p, |rays j i|) * y j := by
              refine Finset.sum_congr rfl ?_
              intro j hj
              rw [div_eq_mul_inv]
              ring

end ReasLib.Optimization.IntegerProgramming
