/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.Nat.Nth

/-!
# Subsequences selected by feasibility

`feasibleSubsequence Q y` enumerates the terms of a sequence `y` whose
values lie in `Q`, in their original index order. The position of a feasible
term is the number of feasible indices strictly before it. If the requested
position is beyond the enumeration, the definition returns `y 0`.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course*,
  Chapter 3.
-/

@[expose] public section

universe u

/-- Sample the sequence `y` at the zero-based enumeration of the indices `j` with `y j ∈ Q`.
If the requested index is past the end of the enumeration, `Nat.nth` returns `0`, so the
selected term is `y 0`. -/
noncomputable abbrev feasibleSubsequence {α : Type u} (Q : Set α) (y : ℕ → α) (i : ℕ) : α :=
  y (Nat.nth (fun j ↦ y j ∈ Q) i)

/-- If `y k ∈ Q`, selecting the term at the position given by the number of feasible indices
strictly before `k` recovers `y k`. -/
theorem feasibleSubsequence_count_eq_self_of_feasible {α : Type u}
    (Q : Set α) (y : ℕ → α) {k : ℕ} (hk : y k ∈ Q) :
    feasibleSubsequence Q y (@Nat.count (fun j ↦ y j ∈ Q) (Classical.decPred _) k) = y k := by
  simpa [feasibleSubsequence] using congrArg y (@Nat.nth_count _ (Classical.decPred _) _ hk)
