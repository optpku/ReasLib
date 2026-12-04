/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Zhiyan Wang, Zaiwen Wen
-/

module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# Real-valued convex conjugacy and affine minorants

The real-valued conjugate on a real inner product space is the conditional
supremum of the inner-product pairing minus the original function.
Lean's real supremum is zero when the range is unbounded above. In coordinate
space, an affine function with a given slope and offset is a minorant
exactly when the corresponding range is bounded above and its supremum
does not exceed the offset subtracted in the affine function.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 12.
-/

@[expose] public section

open scoped InnerProductSpace

universe u

namespace ConvexAnalysis

/-- The real convex conjugate, expressed by the supremum of the inner-product pairing minus
the original function. The real supremum is zero when the range is unbounded above. -/
noncomputable def conjugate {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (x : E) : ℝ :=
  sSup (Set.range (fun z ↦ ⟪x, z⟫_ℝ - f z))

/-- Evaluation of the real convex conjugate as its defining supremum. -/
theorem conjugate_apply {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (x : E) :
    conjugate f x = sSup (Set.range (fun z ↦ ⟪x, z⟫_ℝ - f z)) := by
  -- Unfolding `conjugate` exposes the identical supremum expression.
  rfl

end ConvexAnalysis
