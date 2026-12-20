/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NoncommRing

/-!
# Finite summation by parts

The forward difference of a product of two ring-valued sequences splits into two
terms with the factors in their original order. Summing this identity over
`Finset.range N` telescopes to the difference of the endpoint products.
Rearranging gives summation by parts, transferring the forward difference from
the first factor to the second and shifting the first factor by one index.
-/

open scoped BigOperators

variable {α : Type*} [Ring α]

/-- The product difference splits into two ordered forward-difference terms. -/
private theorem Finset.forwardDiff_mul_step (a b : ℕ → α) (n : ℕ) :
    (a (n + 1) - a n) * b n + a (n + 1) * (b (n + 1) - b n)
      = a (n + 1) * b (n + 1) - a n * b n := by
  noncomm_ring

/-- The finite sum of the two product-difference terms equals the difference of the endpoint products. -/
public theorem Finset.sum_range_forwardDiff_mul_add_mul_forwardDiff (a b : ℕ → α) :
    ∀ N : ℕ,
      (∑ n ∈ Finset.range N,
        ((a (n + 1) - a n) * b n + a (n + 1) * (b (n + 1) - b n)))
        = a N * b N - a 0 * b 0
  | 0 => by
      simp
  | N + 1 => by
      calc
        (∑ n ∈ Finset.range (N + 1),
            ((a (n + 1) - a n) * b n + a (n + 1) * (b (n + 1) - b n)))
            = (∑ n ∈ Finset.range N,
                ((a (n + 1) - a n) * b n + a (n + 1) * (b (n + 1) - b n))) +
                ((a (N + 1) - a N) * b N + a (N + 1) * (b (N + 1) - b N)) := by
              simp [Finset.sum_range_succ]
        _ = (a N * b N - a 0 * b 0) +
              ((a (N + 1) - a N) * b N + a (N + 1) * (b (N + 1) - b N)) := by
              rw [Finset.sum_range_forwardDiff_mul_add_mul_forwardDiff a b N]
        _ = (a N * b N - a 0 * b 0) +
              (a (N + 1) * b (N + 1) - a N * b N) := by
              rw [Finset.forwardDiff_mul_step a b N]
        _ = a (N + 1) * b (N + 1) - a 0 * b 0 := by
              noncomm_ring

/-- Finite summation by parts expresses a weighted forward difference using the endpoint products and the complementary weighted difference. -/
public theorem Finset.sum_range_forwardDiff_mul (a b : ℕ → α) (N : ℕ) :
    (∑ n ∈ Finset.range N, (a (n + 1) - a n) * b n)
      = a N * b N - a 0 * b 0 - ∑ n ∈ Finset.range N, a (n + 1) * (b (n + 1) - b n) := by
  have hdecomp :
      (∑ n ∈ Finset.range N, (a (n + 1) - a n) * b n) +
          (∑ n ∈ Finset.range N, a (n + 1) * (b (n + 1) - b n))
        = a N * b N - a 0 * b 0 := by
    calc
      (∑ n ∈ Finset.range N, (a (n + 1) - a n) * b n) +
          (∑ n ∈ Finset.range N, a (n + 1) * (b (n + 1) - b n))
          = ∑ n ∈ Finset.range N,
              ((a (n + 1) - a n) * b n + a (n + 1) * (b (n + 1) - b n)) := by
              symm
              exact Finset.sum_add_distrib
      _ = a N * b N - a 0 * b 0 := by
            exact Finset.sum_range_forwardDiff_mul_add_mul_forwardDiff a b N
  exact (eq_sub_iff_add_eq).2 hdecomp

