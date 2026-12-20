/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.Algebra.Order.Interval.Finset.SuccPred
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# A cubic bound on sums of squares

For every natural number `k`, the sum of the squares of the integers from
`1` through `k`, computed in `ℚ`, is at most `(k + 1) ^ 3 / 3`.
The proof specializes Faulhaber's formula to exponent two and compares the
resulting polynomial with the cubic bound.

## References

* Yurii Nesterov, *Lectures on Convex Optimization*, Chapter 2.
-/

@[expose] public section

open Finset

/-- For every natural number `k`, the rational sum of squares from `1` to `k` is at most
`(k + 1)^3 / 3`. -/
theorem sum_Icc_sq_le_cubic_third (k : ℕ) :
    (∑ i ∈ Icc 1 k, (i : ℚ) ^ 2) ≤ ((k + 1 : ℚ) ^ 3) / 3 := by
  rw [← Ico_add_one_right_eq_Icc 1 k]
  rw [sum_Ico_pow]
  rw [sum_range_succ, sum_range_succ, sum_range_succ, sum_range_zero]
  norm_num [bernoulli'_zero, bernoulli'_one, bernoulli'_two]
  have hk : (0 : ℚ) ≤ k := by positivity
  nlinarith
