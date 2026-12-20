/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Topology.MetricSpace.Defs
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Sequences

/-!
# Closedness from intersections with closed balls

A subset of a metric space is closed if its intersection with each closed ball
of positive integer radius about a fixed center is closed. Every convergent
sequence in the subset is bounded, so one such intersection contains all its
terms and hence its limit.

## References

* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone
  Operator Theory in Hilbert Spaces*, Chapter 1.
-/

public section

namespace Metric

universe u

variable {α : Type u} [MetricSpace α]

/-- If every intersection of a set with a centered closed ball of positive natural
radius is closed, then the set itself is closed. -/
theorem isClosed_of_isClosed_inter_closedBall_nat (C : Set α) (z : α)
    (hC : ∀ n : ℕ, 1 ≤ n → IsClosed (C ∩ closedBall z n)) :
    IsClosed C := by
  rw [← isSeqClosed_iff_isClosed]
  intro u x hu hx
  obtain ⟨n, hn, hrange⟩ : ∃ n : ℕ, 1 ≤ n ∧ Set.range u ⊆ closedBall z n := by
    obtain ⟨r, hr, hsubset⟩ := (isBounded_range_of_tendsto u hx).subset_closedBall_lt 0 z
    refine ⟨Nat.ceil r, Nat.one_le_ceil_iff.mpr hr, ?_⟩
    exact hsubset.trans <| closedBall_subset_closedBall (Nat.le_ceil r)
  have hu_inter : ∀ k, u k ∈ C ∩ closedBall z n := by
    intro k
    exact ⟨hu k, hrange (Set.mem_range_self k)⟩
  have hx_inter : x ∈ C ∩ closedBall z n := by
    exact (hC n hn).mem_of_tendsto hx (Filter.Eventually.of_forall hu_inter)
  exact hx_inter.1

end Metric
