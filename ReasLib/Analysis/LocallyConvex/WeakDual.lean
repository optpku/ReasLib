/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
-/

module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Closed convex membership in the weak dual

A continuous linear functional belongs to a weak-* closed convex set if
and only if, in every direction, some functional in the set has an
evaluation at least as large. Hahn–Banach separation gives the converse
because every continuous linear functional on the weak dual is evaluation
at a vector of the original space.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 14.
-/

public section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A functional belongs to a weak-* closed convex set exactly when, in each direction,
its value is bounded above by the value of some functional in the set. -/
lemma WeakDual.mem_closedConvex_iff_eval_le
    {S : Set (WeakDual ℝ E)} {ξ : WeakDual ℝ E}
    (h_conv : Convex ℝ S) (h_closed : IsClosed S) :
    ξ ∈ S ↔ ∀ d : E, ∃ η ∈ S, ξ d ≤ η d := by
  constructor
  · intro hξ d
    -- Inside `S`, the evaluation inequality is realized by `ξ` itself.
    exact ⟨ξ, hξ, le_rfl⟩
  · intro h_eval
    -- Specialize real Hahn–Banach separation to the weak-dual evaluation functionals.
    rw [← @iInter_halfSpaces_eq (WeakDual ℝ E) _ _ _ S
      (WeakBilin.instIsTopologicalAddGroup (topDualPairing ℝ E))
      (WeakBilin.instContinuousSMul (topDualPairing ℝ E))
      (WeakBilin.locallyConvexSpace (B := topDualPairing ℝ E)) h_conv h_closed]
    rw [Set.mem_iInter]
    intro l
    obtain ⟨d, rfl⟩ :=
      LinearMap.dualEmbedding_surjective (topDualPairing ℝ E) l
    obtain ⟨η, hηS, hle⟩ := h_eval d
    refine ⟨η, hηS, ?_⟩
    change ξ d ≤ η d
    exact hle
