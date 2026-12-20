/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import ReasLib.Analysis.Convex.Subdifferential.AffineSupport
public import ReasLib.Set.Operator.Precomposition

/-!
# Subdifferential under reflection

For functions on a real inner-product space with values coerced to the extended reals,
a vector is a subgradient of `y ↦ f (-y)` at `x` exactly when its negative is a
subgradient of `f` at `-x`. Thus reflecting a function negates both the base point
and the subgradient vectors in its subdifferential operator.

## References

* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone Operator
  Theory in Hilbert Spaces* (2017), Chapter 16.
-/

public section

open scoped InnerProductSpace Pointwise

namespace ERealFunction

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A vector `u` is a subgradient of the argument reflection `y ↦ f (-y)` at `x`
exactly when `-u` is a subgradient of `f` at `-x`. The affine-minorant
inequalities correspond by negating the test point and both inner-product arguments. -/
@[simp] theorem mem_subdifferential_reverse_iff
    {α : Type*} [CoeTC α EReal] (f : H → α) (x u : H) :
    u ∈ subdifferential (fun y ↦ f (-y)) x ↔
      u ∈ (-SetValuedOperator.reverse (subdifferential f)) x := by
  change u ∈ subdifferential (fun y ↦ f (-y)) x ↔
    u ∈ -(SetValuedOperator.reverse (subdifferential f) x)
  simp only [Set.mem_neg, SetValuedOperator.mem_reverse_iff, mem_subdifferential_iff]
  constructor <;> intro h y <;>
    simpa only [sub_eq_add_neg, inner_add_left, inner_neg_left, inner_neg_right,
      neg_add_rev, neg_neg, add_comm] using h (-y)

/-- The subdifferential of the argument reflection `y ↦ f (-y)` is the negative
of the reversal of the subdifferential of `f`. Pointwise, its value set at `x`
is the negation of the original value set at `-x`. -/
theorem subdifferential_reverse_eq_neg_reverse
    {α : Type*} [CoeTC α EReal] (f : H → α) :
    subdifferential (fun y ↦ f (-y)) = -SetValuedOperator.reverse (subdifferential f) := by
  funext x
  exact Set.ext (fun u ↦ mem_subdifferential_reverse_iff f x u)

end ERealFunction
