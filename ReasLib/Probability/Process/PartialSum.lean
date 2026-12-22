/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

/- Project credit: https://github.com/optpku/ReasBook -/

module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Basic.Real.Basic

/-!
# Real partial sums and the coordinate process

The coordinate process evaluates a real sequence at each natural
time. The partial sum at time `n` adds the first `n` terms, starting
at index zero. Subtracting two nested partial sums gives the sum
over the interval of indices between them.

The module also records the one-based indexing convention and the
successor identities for shifted partial sums.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapters 5 and 9.
-/

@[expose] public section

open scoped BigOperators

universe u

variable {Ω : Type u}

noncomputable section

/-- The coordinate process on the path space `ℝ^ℕ`. -/
def coordinateProcess (n : ℕ) : (ℕ → ℝ) → ℝ :=
  fun ω ↦ ω n

/-- The partial sum `Sₙ = X₀ + ⋯ + Xₙ₋₁` of a `0`-based real sequence `X 0, X 1, …`. For the
textbook indexing `X₁, X₂, …`, apply this definition to `fun k ↦ X (k + 1)`. -/
def partialSum (X : ℕ → Ω → ℝ) (n : ℕ) : Ω → ℝ :=
  fun ω ↦ ∑ i ∈ Finset.range n, X i ω

-- Proof sketch: unfold `partialSum`; it is exactly the finite sum over `Finset.range n`.
/-- The partial sum evaluates pointwise as the sum of the first `n` terms. -/
theorem partialSum_apply (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    partialSum X n ω = ∑ i ∈ Finset.range n, X i ω := by
  -- This is exactly the defining finite sum.
  rfl

/-- The empty partial sum is zero. -/
theorem partialSum_zero (W : ℕ → Ω → ℝ) :
    partialSum W 0 = 0 := by
  funext ω
  simp [partialSum]

/-- The next partial sum adds one increment, as a function on paths. -/
theorem partialSum_succ (W : ℕ → Ω → ℝ) (n : ℕ) :
    partialSum W (n + 1) = partialSum W n + W n := by
  funext ω
  simp [partialSum, Finset.sum_range_succ]

/-- Split a partial sum at `m` into a prefix and a block of `n` later terms. -/
theorem partialSum_range_add (W : ℕ → Ω → ℝ) (m n : ℕ) (ω : Ω) :
    partialSum W (m + n) ω = partialSum W m ω + ∑ i ∈ Finset.range n, W (m + i) ω := by
  exact Finset.sum_range_add (fun i ↦ W i ω) m n

/-- The one-based partial sums satisfy the recursion `S_{n+1} = S_n + X_{n+1}`. -/
theorem partialSum_shift_succ (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    partialSum (fun k ↦ X (k + 1)) (n + 1) ω =
      partialSum (fun k ↦ X (k + 1)) n ω + X (n + 1) ω := by
  exact congrFun (partialSum_succ (fun k ↦ X (k + 1)) n) ω

-- Proof sketch: rewrite the shifted `0`-based sum over `Finset.range n` as the textbook sum over
-- `Finset.Icc 1 n`.
/-- For the textbook sequence `X₁, X₂, …`, represented by `fun k ↦ X (k + 1)`, the partial sum is
`Sₙ = X₁ + ⋯ + Xₙ`. -/
theorem partialSum_textbook_apply (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    partialSum (fun k ↦ X (k + 1)) n ω = ∑ i ∈ Finset.Icc 1 n, X i ω := by
  -- Reindex the shifted range sum as the interval `Icc 1 n`.
  rw [partialSum]
  rw [← Finset.Ico_add_one_right_eq_Icc]
  rw [Finset.sum_Ico_eq_sum_range]
  simp [Nat.add_comm]

/-- The tail increment from `k` to `n` is the corresponding `Ico` sum. -/
lemma partialSum_sub_eq_sum_Ico (X : ℕ → Ω → ℝ) {k n : ℕ} (hk : k ≤ n) (ω : Ω) :
    partialSum X n ω - partialSum X k ω = ∑ i ∈ Finset.Ico k n, X i ω := by
  -- Split the long partial sum into the prefix up to `k` and the future block `Ico k n`.
  rw [partialSum_apply, partialSum_apply]
  have hsplit :
      ∑ i ∈ Finset.range n, X i ω =
        ∑ i ∈ Finset.range k, X i ω + ∑ i ∈ Finset.Ico k n, X i ω := by
    simpa using (Finset.sum_range_add_sum_Ico (fun i ↦ X i ω) hk).symm
  have hdiff := congrArg (fun x : ℝ ↦ x - ∑ i ∈ Finset.range k, X i ω) hsplit
  simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hdiff

namespace ProbabilityTheory

/-- The shifted partial-sum process of the real increments `Y` sums coordinates
`0` through `n` at time `n`. -/
abbrev shiftedPartialSum (Y : ℕ → Ω → ℝ) : ℕ → Ω → ℝ :=
  fun n ↦ partialSum Y (n + 1)

/-- The difference of consecutive shifted partial sums is the next increment. -/
lemma shiftedPartialSum_succ_sub {Y : ℕ → Ω → ℝ} (n : ℕ) (ω : Ω) :
    shiftedPartialSum Y (n + 1) ω - shiftedPartialSum Y n ω = Y (n + 1) ω := by
  -- The tail between consecutive shifted partial sums is a singleton.
  simpa only [shiftedPartialSum, Nat.Ico_succ_singleton, Finset.sum_singleton] using
    partialSum_sub_eq_sum_Ico Y (Nat.le_succ (n + 1)) ω

end ProbabilityTheory
