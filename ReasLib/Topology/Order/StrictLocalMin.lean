/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Topology.Order.LocalExtr

/-!
# Strict local minima

A function into a preorder has a strict local minimum at a point if its
value there is strictly smaller than its values throughout some punctured
neighborhood. The file relates this filter condition to ordinary local
minimality and shows that every strict local minimum is a local minimum.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*,
  Chapter 1.
-/

public section

namespace ReasLib

open scoped Topology

universe u v

variable {α : Type u} {β : Type v} [TopologicalSpace α] [Preorder β]

/-- A function `f` has a strict local minimum at `a` when `f a < f x` eventually
holds on the punctured neighborhood `𝓝[≠] a`. -/
@[expose] def IsStrictLocalMin (f : α → β) (a : α) : Prop :=
  ∀ᶠ x in 𝓝[≠] a, f a < f x

namespace IsStrictLocalMin

/-- A strict local minimizer is, in particular, a local minimizer. -/
theorem isLocalMin {f : α → β} {a : α} (h : IsStrictLocalMin f a) :
    IsLocalMin f a := by
  rw [IsLocalMin, ← nhdsNE_sup_pure]
  exact Filter.mem_sup.2 ⟨h.mono (fun _ hx ↦ le_of_lt hx), by simp⟩

/-- A strict local minimizer satisfies a strict inequality on a punctured neighborhood. -/
theorem eventually_lt {f : α → β} {a : α} (h : IsStrictLocalMin f a) :
    ∀ᶠ x in 𝓝[≠] a, f a < f x := by
  exact h

end IsStrictLocalMin

/-- A point `a` is a strict local minimizer of `f` exactly when it is a local
minimizer and `f a < f x` eventually holds on the punctured neighborhood `𝓝[≠] a`. -/
theorem isStrictLocalMin_iff (f : α → β) (a : α) :
    IsStrictLocalMin f a ↔ IsLocalMin f a ∧ ∀ᶠ x in 𝓝[≠] a, f a < f x := by
  exact ⟨fun h ↦ ⟨h.isLocalMin, h.eventually_lt⟩, And.right⟩

/-- Strict local minimality is equivalent to strict inequality on the punctured neighborhood. -/
theorem isStrictLocalMin_iff_eventually_lt (f : α → β) (a : α) :
    IsStrictLocalMin f a ↔ ∀ᶠ x in 𝓝[≠] a, f a < f x :=
  Iff.rfl

end ReasLib
