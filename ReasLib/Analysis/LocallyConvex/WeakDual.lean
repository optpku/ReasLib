/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.LocallyConvex.Separation
import ReasLib.Analysis.LocallyConvex.WeakDualSeparation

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
    ξ ∈ S ↔ ∀ d : E, ∃ η ∈ S, ξ d ≤ η d :=
  mem_closedConvex_iff_eval h_conv h_closed
