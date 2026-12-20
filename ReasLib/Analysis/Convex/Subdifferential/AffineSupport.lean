/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Set.Graph
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Data.EReal.Operations

/-!
# The subdifferential as affine support

For a function on a real inner-product space with values coercing to
`EReal`, the subdifferential at `x` collects the vectors `u` for which
`y ↦ f x + ⟪y - x, u⟫` is a global affine minorant. A point is
subdifferentiable exactly when it is in the domain of this set-valued
operator.

## References

* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone Operator
  Theory in Hilbert Spaces* (2017), Chapter 16.
-/

@[expose] public section

open scoped InnerProductSpace

universe u

namespace ERealFunction

noncomputable section

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The subdifferential of a function with codomain coercing to `EReal` sends
`x` to the set of vectors `u` for which the affine function
`y ↦ ⟪y - x, u⟫ + f x` minorizes `f` everywhere, with function values taken in
`EReal`. This applies directly to both `EReal`-valued and `]-∞,+∞]`-valued
functions. -/
def subdifferential {α : Type*} [CoeTC α EReal] (f : H → α) : SetValuedOperator H H :=
  fun x ↦ {u | ∀ y : H, (⟪y - x, u⟫_ℝ : EReal) + (f x : EReal) ≤ (f y : EReal)}

/-- The function `f` is subdifferentiable at `x` when `x` belongs to the domain of the
subdifferential operator. -/
abbrev SubdifferentiableAt {α : Type*} [CoeTC α EReal] (f : H → α) (x : H) : Prop :=
  x ∈ SetValuedOperator.dom (subdifferential f)

/-- Subdifferentiability at `x` is membership of `x` in the domain of the subdifferential
operator. -/
@[simp] theorem subdifferentiableAt_iff_mem_dom
    {α : Type*} [CoeTC α EReal] (f : H → α) (x : H) :
    SubdifferentiableAt f x ↔ x ∈ SetValuedOperator.dom (subdifferential f) :=
  Iff.rfl

/-- Membership in the subdifferential is exactly the global affine-minorant inequality. -/
@[simp] theorem mem_subdifferential_iff
    {α : Type*} [CoeTC α EReal] (f : H → α) (x u : H) :
    u ∈ subdifferential f x ↔
      ∀ y : H, (⟪y - x, u⟫_ℝ : EReal) + (f x : EReal) ≤ (f y : EReal) :=
  Iff.rfl

end

end ERealFunction
