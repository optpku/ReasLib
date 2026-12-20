/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Path energy of Euclidean coordinate prefixes

`nesterovChainQuadraticForm` sums the squares of the two endpoints of a
coordinate prefix and the squared differences across consecutive coordinates
in that prefix. This quadratic form is nonnegative and bounded above by four
times the squared Euclidean norm of the full vector.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course*, Chapter 2.
-/

public section

noncomputable section

open scoped BigOperators

variable {n : ℕ}

namespace EuclideanSpace

/-- Restrict a vector in `ℝⁿ` to its first `k.1 + 1` coordinates. -/
private def chainPrefix (k : Fin n) (h : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin (k.1 + 1)) :=
  (EuclideanSpace.equiv (Fin (k.1 + 1)) ℝ).symm
    (fun i ↦ h (Fin.castLE (Nat.succ_le_of_lt k.2) i))

/-- Each coordinate of the restricted vector is the corresponding coordinate of the original vector. -/
private theorem chainPrefix_apply (k : Fin n) (h : EuclideanSpace ℝ (Fin n)) (i : Fin (k.1 + 1)) :
    chainPrefix k h i = h (Fin.castLE (Nat.succ_le_of_lt k.2) i) := by
  -- The restricted vector was defined by transporting exactly these first coordinates.
  simp [chainPrefix]

end EuclideanSpace

/-- The path energy of the first `k.val + 1` coordinates is the sum of the squared endpoints
and squared differences between consecutive coordinates. -/
@[expose] def nesterovChainQuadraticForm (k : Fin n) (h : EuclideanSpace ℝ (Fin n)) : ℝ :=
  let h' := (EuclideanSpace.equiv (Fin (k.1 + 1)) ℝ).symm
    (fun i ↦ h (Fin.castLE (Nat.succ_le_of_lt k.2) i))
  h' 0 ^ 2 +
    (∑ i : Fin k.1,
      (h' (Fin.castLE (Nat.le_succ k.1) i) - h' i.succ) ^ 2) +
    h' (Fin.last k.1) ^ 2

/-- The chain quadratic form is nonnegative because it is a sum of squares. -/
-- Proof sketch: expand `nesterovChainQuadraticForm`; each summand is a square, hence nonnegative,
-- and finite sums of nonnegative terms remain nonnegative.
theorem nesterovChainQuadraticForm_nonneg (k : Fin n) (h : EuclideanSpace ℝ (Fin n)) :
    0 ≤ nesterovChainQuadraticForm k h := by
  -- Expand the quadratic form so positivity can read off the square terms directly.
  simp only [nesterovChainQuadraticForm]
  positivity

/-- The chain quadratic form is bounded by four times the Euclidean squared norm. -/
-- Proof sketch: bound each difference square by `2 a^2 + 2 b^2`, sum over the chain
-- `0, …, k`, and compare the resulting coordinate sum with `‖h‖^2`.
theorem nesterovChainQuadraticForm_le_four_mul_norm_sq (k : Fin n) (h : EuclideanSpace ℝ (Fin n)) :
    nesterovChainQuadraticForm k h ≤ 4 * ‖h‖ ^ 2 := by
  let h' := EuclideanSpace.chainPrefix k h
  -- Each chain edge satisfies the textbook estimate `(a - b)^2 ≤ 2 a^2 + 2 b^2`.
  have hedge :
      ∀ i : Fin k.1,
        (h' (Fin.castLE (Nat.le_succ k.1) i) - h' i.succ) ^ 2
          ≤ 2 * (h' (Fin.castLE (Nat.le_succ k.1) i)) ^ 2 + 2 * (h' i.succ) ^ 2 := by
    intro i
    nlinarith [sq_nonneg (h' (Fin.castLE (Nat.le_succ k.1) i) + h' i.succ)]
  have hsum_edges :
      (∑ i : Fin k.1, (h' (Fin.castLE (Nat.le_succ k.1) i) - h' i.succ) ^ 2)
        ≤ ∑ i : Fin k.1,
            (2 * (h' (Fin.castLE (Nat.le_succ k.1) i)) ^ 2 + 2 * (h' i.succ) ^ 2) := by
    refine Finset.sum_le_sum ?_
    intro i hi
    exact hedge i
  have hsum_expand :
      (∑ i : Fin k.1,
          (2 * (h' (Fin.castLE (Nat.le_succ k.1) i)) ^ 2 + 2 * (h' i.succ) ^ 2)) =
        2 * (∑ i : Fin k.1, (h' (Fin.castLE (Nat.le_succ k.1) i)) ^ 2) +
          2 * (∑ i : Fin k.1, (h' i.succ) ^ 2) := by
    rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
  -- The prefix square sum is a partial coordinate sum of `‖h‖^2`.
  have hprefix_le :
      (∑ i : Fin (k.1 + 1), (h' i) ^ 2) ≤ ‖h‖ ^ 2 := by
    let g : ℕ → ℝ := fun i ↦ if hi : i < n then h ⟨i, hi⟩ ^ 2 else 0
    have hprefix_eq :
        (∑ i : Fin (k.1 + 1), (h' i) ^ 2) = ∑ i ∈ Finset.range (k.1 + 1), g i := by
      calc
        (∑ i : Fin (k.1 + 1), (h' i) ^ 2) = ∑ i : Fin (k.1 + 1), g i := by
            refine Finset.sum_congr rfl ?_
            intro i hi
            have hi_lt_n : (i : ℕ) < n := lt_of_lt_of_le i.2 (Nat.succ_le_of_lt k.2)
            change (EuclideanSpace.chainPrefix k h i) ^ 2 = g i
            rw [EuclideanSpace.chainPrefix_apply]
            simp only [g, dite_eq_left hi_lt_n]
            rfl
        _ = ∑ i ∈ Finset.range (k.1 + 1), g i := Fin.sum_univ_eq_sum_range g (k.1 + 1)
    have hnorm_eq :
        ‖h‖ ^ 2 = ∑ i ∈ Finset.range n, g i := by
      calc
        ‖h‖ ^ 2 = ∑ i : Fin n, (h i) ^ 2 := by
            exact EuclideanSpace.real_norm_sq_eq h
        _ = ∑ i : Fin n, g i := by
            refine Finset.sum_congr rfl ?_
            intro i hi
            simp [g, i.2]
        _ = ∑ i ∈ Finset.range n, g i := Fin.sum_univ_eq_sum_range g n
    rw [hprefix_eq, hnorm_eq]
    refine Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (Nat.succ_le_of_lt k.2)) ?_
    intro i hi _
    have hi_lt_n := Finset.mem_range.mp hi
    simpa only [g, dite_eq_left hi_lt_n] using sq_nonneg (h ⟨i, hi_lt_n⟩)
  have hcast_eq :
      (∑ i : Fin (k.1 + 1), (h' i) ^ 2) =
        (∑ i : Fin k.1, (h' (Fin.castLE (Nat.le_succ k.1) i)) ^ 2) + (h' (Fin.last k.1)) ^ 2 := by
    calc
      (∑ i : Fin (k.1 + 1), (h' i) ^ 2)
          = (∑ i : Fin k.1, (h' i.castSucc) ^ 2) + (h' (Fin.last k.1)) ^ 2 := by
              rw [Fin.sum_univ_castSucc]
      _ = (∑ i : Fin k.1, (h' (Fin.castLE (Nat.le_succ k.1) i)) ^ 2) + (h' (Fin.last k.1)) ^ 2 := by
            congr 1
  have hsucc_eq :
      (∑ i : Fin (k.1 + 1), (h' i) ^ 2) =
        (h' 0) ^ 2 + (∑ i : Fin k.1, (h' i.succ) ^ 2) := by
    rw [Fin.sum_univ_succ]
  -- Combine the edge estimate with the prefix/full norm comparison.
  calc
    nesterovChainQuadraticForm k h
        = h' 0 ^ 2 +
            (∑ i : Fin k.1, (h' (Fin.castLE (Nat.le_succ k.1) i) - h' i.succ) ^ 2) +
            h' (Fin.last k.1) ^ 2 := by
              rfl
    _ ≤ 4 * ∑ i : Fin (k.1 + 1), (h' i) ^ 2 := by
      linarith only [hsum_edges, hsum_expand, hcast_eq, hsucc_eq,
        sq_nonneg (h' 0), sq_nonneg (h' (Fin.last k.1))]
    _ ≤ 4 * ‖h‖ ^ 2 := by
      exact mul_le_mul_of_nonneg_left hprefix_le (by positivity)
