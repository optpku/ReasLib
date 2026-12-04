/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long, Zichen Wang, Wanli Ma, Qiming Dai, Zaiwen Wen
-/

module

public import Mathlib.Order.Monotone.Basic

/-!
# Antitone sequences and monotone minorants

A sequence in a preorder is antitone exactly when each successor term is at most
its predecessor. For a complete-lattice-valued function on a preorder, taking the
infimum of its values on the upper set of each point yields its greatest monotone
minorant.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course*,
  Chapter 1.
* R. Tyrrell Rockafellar, *Convex Analysis*, Section 9.
-/

public section

/-- A sequence in a preorder is antitone if and only if each successor term is at most
its predecessor. -/
theorem antitone_nat_iff_succ_le {α : Type*} [Preorder α] {f : ℕ → α} :
    Antitone f ↔ ∀ n : ℕ, f (n + 1) ≤ f n := by
  exact ⟨fun hf n ↦ hf (Nat.le_succ n), antitone_nat_of_succ_le⟩
