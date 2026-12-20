/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Group.Uniform

/-!
# Separation by evaluations in the weak dual

A point of the weak-* dual belongs to a closed convex set exactly when,
in every direction of the original normed space, some member of the set
has evaluation at least as large as the point's evaluation. The proof
uses closed convex separation and the fact that continuous linear
functionals on the weak-* dual are evaluations at vectors of the
original space.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming* (2006), Chapter 14.
-/

public section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A weak-* closed convex subset of `WeakDual ℝ E` is
exactly the intersection of the evaluation halfspaces that contain it. -/
lemma WeakDual.mem_closedConvex_iff_eval
    {S : Set (WeakDual ℝ E)} {ξ : (WeakDual ℝ E)}
    (h_conv : Convex ℝ S) (h_closed : IsClosed S) :
    ξ ∈ S ↔ ∀ d : E, ∃ η ∈ S, ξ d ≤ η d := by
  constructor
  · intro hξ d
    -- Membership is witnessed by the same point of the closed convex set.
    exact ⟨ξ, hξ, le_rfl⟩
  · intro h_eval
    -- Every continuous linear functional on the weak dual is evaluation at some vector `d`.
    rw [← @iInter_halfSpaces_eq (E := WeakDual ℝ E) (s := S) _ _ _
      (WeakDual.instIsTopologicalAddGroup (𝕜 := ℝ) (E := E))
      (WeakDual.instContinuousSMul (𝕜 := ℝ) (E := E) ℝ)
      (WeakBilin.locallyConvexSpace (B := topDualPairing ℝ E)) h_conv h_closed]
    rw [Set.mem_iInter]
    intro l
    obtain ⟨d, rfl⟩ :=
      LinearMap.dualEmbedding_surjective (topDualPairing ℝ E) l
    obtain ⟨η, hηS, hle⟩ := h_eval d
    refine ⟨η, hηS, ?_⟩
    change ξ d ≤ η d
    exact hle
