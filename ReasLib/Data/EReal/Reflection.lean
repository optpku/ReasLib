/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.EReal.Basic

/-!
# Reflection of extended-real functions

Reflection on an additive group sends a function `f` to the function
`x ↦ f (-x)`, denoted by `fᵛ` in the corresponding scope. The operation is
available both for functions valued in all extended reals and for functions
valued in the subtype strictly above negative infinity.

## References

* Heinz H. Bauschke and Patrick L. Combettes,
  *Convex Analysis and Monotone Operator Theory in Hilbert Spaces*, Chapter 13.
-/

@[expose] public section

universe u

namespace ERealFunction

variable {H : Type u} [AddGroup H]

/-- The reflection of an extended-real-valued function is the precomposition `x ↦ f (-x)`. -/
def reverse (f : H → EReal) : H → EReal :=
  fun x ↦ f (-x)

scoped postfix:max "ᵛ" => ERealFunction.reverse

/-- Evaluating the reflection rewrites it as the pointwise formula `f (-x)`. -/
@[simp] theorem reverse_apply (f : H → EReal) (x : H) :
    fᵛ x = f (-x) :=
  rfl

end ERealFunction

namespace Function

variable {H : Type u} [AddGroup H]

/-- The reflection of an `]-∞,+∞]`-valued function is the precomposition `x ↦ f (-x)`. -/
def reverse (f : H → Set.Ioi (⊥ : EReal)) : H → Set.Ioi (⊥ : EReal) :=
  fun x ↦ f (-x)

scoped postfix:max "ᵛ" => Function.reverse

/-- Evaluating the reflection rewrites it as the pointwise formula `f (-x)`. -/
@[simp] theorem reverse_apply (f : H → Set.Ioi (⊥ : EReal)) (x : H) :
    fᵛ x = f (-x) :=
  rfl

end Function
