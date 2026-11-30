module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic

public section

open scoped BigOperators

namespace Finset

/-- A termwise bound by successive decreases telescopes over a finite initial segment. -/
theorem sum_range_le_of_term_le_sub {a b : ℕ → ℝ} {N : ℕ}
    (h : ∀ k < N, a k ≤ b k - b (k + 1)) :
    ∑ k ∈ Finset.range N, a k ≤ b 0 - b N := by
  calc
    ∑ k ∈ Finset.range N, a k ≤
        ∑ k ∈ Finset.range N, (b k - b (k + 1)) := by
      exact Finset.sum_le_sum (fun k hk => h k (Finset.mem_range.mp hk))
    _ = b 0 - b N := by
      exact Finset.sum_range_sub' b N

end Finset
