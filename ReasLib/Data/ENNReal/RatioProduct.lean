/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Basic.ENNReal.BigOperators

/-!
# A bound for products of weight ratios

For nonnegative weights `a j` and a common offset `c`, the product of the first
`m` ratios `a j / (a j + c)` is at most `(1 + c * ∑ j, (a j)⁻¹)⁻¹`, where
the sum runs over those same indices. The ratios are formed in `NNReal`, while the
reciprocals and the bound are taken in `ℝ≥0∞` so that zero weights are covered.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 17.
-/

public section

open scoped ENNReal

namespace ENNReal

/-- Multiplying the inverse of `1 + c * s` by the weight ratio `a / (a + c)` is bounded
above by the result of adding `1 / a` to `s` in the inverse expression. -/
private lemma ratio_mul_inv_one_add_le
    (a c : NNReal) (s : ℝ≥0∞) :
    (((a / (a + c) : NNReal) : ℝ≥0∞) * (1 + (c : ℝ≥0∞) * s)⁻¹) ≤
      (1 + (c : ℝ≥0∞) * (s + (a : ℝ≥0∞)⁻¹))⁻¹ := by
  let A : ℝ≥0∞ := a
  let C : ℝ≥0∞ := c
  let u : ℝ≥0∞ := 1 + C * s
  let v : ℝ≥0∞ := 1 + C * A⁻¹
  have hden_le : 1 + C * (s + A⁻¹) ≤ u * v := by
    have htail :
        C * A⁻¹ ≤ C * A⁻¹ + (C * s) * (C * A⁻¹) := by
      exact le_add_of_nonneg_right bot_le
    calc
      1 + C * (s + A⁻¹) = 1 + C * s + C * A⁻¹ := by
        rw [mul_add, add_assoc]
      _ ≤ 1 + C * s + (C * A⁻¹ + (C * s) * (C * A⁻¹)) := by
        simpa [add_assoc, add_left_comm, add_comm] using add_le_add_left htail (1 + C * s)
      _ = u * v := by
        simp [u, v, mul_add, add_assoc, add_left_comm, add_comm, mul_assoc,
          mul_left_comm, mul_comm]
  have hratio_mul : (((a / (a + c) : NNReal) : ℝ≥0∞) * v) ≤ 1 := by
    by_cases ha : a = 0
    · -- Proof comment: if `a = 0`, then the branch ratio already vanishes.
      subst ha
      simp [v]
    · have hden_nn_pos : 0 < a + c := by
        exact lt_of_lt_of_le (pos_iff_ne_zero.mpr ha) (le_add_of_nonneg_right c.2)
      have hden_nn_ne : a + c ≠ 0 := ne_of_gt hden_nn_pos
      have hden_ne : A + C ≠ 0 := by
        simpa [A, C] using hden_nn_ne
      have hA_ne_zero : A ≠ 0 := by
        simpa [A] using ha
      have hcore :
          (A / (A + C)) * v ≤ 1 := by
        rw [show (A / (A + C)) * v = (A * v) * (A + C)⁻¹ by
              rw [ENNReal.div_eq_inv_mul]
              ac_rfl]
        rw [ENNReal.mul_inv_le_iff hden_ne (by simp [A, C])]
        calc
          A * v = A + C := by
            calc
              A * v = A * (1 + C * A⁻¹) := by rfl
              _ = A + C * (A * A⁻¹) := by
                rw [mul_add, mul_one]
                ac_rfl
              _ = A + C * 1 := by
                rw [ENNReal.mul_inv_cancel hA_ne_zero ENNReal.coe_ne_top]
              _ = A + C := by simp
          _ ≤ 1 * (A + C) := by simp
      have hratio_eq : ((a / (a + c) : NNReal) : ℝ≥0∞) = A / (A + C) := by
        simpa [A, C] using (ENNReal.coe_div hden_nn_ne)
      simpa [hratio_eq] using hcore
  rw [ENNReal.le_inv_iff_mul_le]
  calc
    (((a / (a + c) : NNReal) : ℝ≥0∞) * u⁻¹) * (1 + C * (s + A⁻¹)) ≤
        (((a / (a + c) : NNReal) : ℝ≥0∞) * u⁻¹) * (u * v) := by
          exact mul_le_mul_right hden_le _
    _ = (((a / (a + c) : NNReal) : ℝ≥0∞) * (u⁻¹ * u)) * v := by
          ac_rfl
    _ ≤ ((((a / (a + c) : NNReal) : ℝ≥0∞) * 1) : ℝ≥0∞) * v := by
          gcongr
          exact ENNReal.inv_mul_le_one u
    _ = (((a / (a + c) : NNReal) : ℝ≥0∞) * v) := by
          simp
    _ ≤ 1 := hratio_mul

/-- The finite product of the ratios `a j / (a j + c)` is bounded above by the inverse
of one plus `c` times the sum of the extended nonnegative reciprocals of `a j`. -/
lemma prod_weight_ratio_le_inv_one_add_mul_sum_inv
    (a : ℕ → NNReal) (c : NNReal) (m : ℕ) :
    Finset.prod (Finset.range m) (fun j ↦ (((a j) / (a j + c) : NNReal) : ℝ≥0∞)) ≤
      (1 + (c : ℝ≥0∞) * (Finset.sum (Finset.range m) fun j ↦ ((a j : ℝ≥0∞)⁻¹)))⁻¹ := by
  induction m generalizing a with
  | zero =>
      -- Proof comment: the empty product is `1`, and the empty reciprocal sum is `0`.
      simp
  | succ m ih =>
      let shiftedSum : ℝ≥0∞ := Finset.sum (Finset.range m) fun j ↦ ((a (j + 1) : ℝ≥0∞)⁻¹)
      have hsum :
          shiftedSum + ((a 0 : ℝ≥0∞)⁻¹) =
            Finset.sum (Finset.range (m + 1)) fun j ↦ ((a j : ℝ≥0∞)⁻¹) := by
        simpa [shiftedSum] using
          (Finset.sum_range_succ' (fun j ↦ ((a j : ℝ≥0∞)⁻¹)) m).symm
      -- Route correction: peel off the first ratio factor, bound the shifted tail by the
      -- induction hypothesis, and absorb the new reciprocal term with the one-step inequality.
      calc
        (Finset.prod (Finset.range (m + 1)) fun j ↦ (((a j) / (a j + c) : NNReal) : ℝ≥0∞)) =
            (Finset.prod (Finset.range m) fun j ↦
              (((a (j + 1)) / (a (j + 1) + c) : NNReal) : ℝ≥0∞)) *
              (((a 0) / (a 0 + c) : NNReal) : ℝ≥0∞) := by
              -- Proof comment: separate the first branch-ratio factor from the shifted tail.
              rw [Finset.prod_range_succ']
        _ ≤ (1 + (c : ℝ≥0∞) * shiftedSum)⁻¹ *
              (((a 0) / (a 0 + c) : NNReal) : ℝ≥0∞) := by
              -- Proof comment: the induction hypothesis controls the shifted tail product.
              gcongr
              simpa [shiftedSum] using ih (a := fun j ↦ a (j + 1))
        _ = (((a 0) / (a 0 + c) : NNReal) : ℝ≥0∞) * (1 + (c : ℝ≥0∞) * shiftedSum)⁻¹ := by
              rw [mul_comm]
        _ ≤ (1 + (c : ℝ≥0∞) * (shiftedSum + ((a 0 : ℝ≥0∞)⁻¹)))⁻¹ := by
              -- Proof comment: absorb the peeled factor into the inverse bound.
              simpa [shiftedSum, add_assoc, add_left_comm, add_comm] using
                ratio_mul_inv_one_add_le (a := a 0) (c := c) (s := shiftedSum)
        _ = (1 + (c : ℝ≥0∞) *
              (Finset.sum (Finset.range (m + 1)) fun j ↦ ((a j : ℝ≥0∞)⁻¹)))⁻¹ := by
              -- Proof comment: restore the shifted reciprocal sum to the standard initial segment.
              rw [hsum]

end ENNReal
