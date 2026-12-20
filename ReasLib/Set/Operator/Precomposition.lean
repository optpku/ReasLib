/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Group.Defs
public import ReasLib.Set.Graph

/-!
# Translation and reversal of set-valued operators

For a set-valued operator on an additive group, translation by `y` evaluates
the operator at `x - y`, and reversal evaluates it at `-x`. The corresponding
simplification lemmas express membership in the resulting sets as membership
in the original operator's value at the transformed input.
-/

@[expose] public section

universe u v

namespace SetValuedOperator

variable {X : Type u} {Y : Type v} [AddGroup X]

/-- The translation of a set-valued operator `A` by `y` sends `x` to the value
of `A` at `x - y`. -/
def translate (A : SetValuedOperator X Y) (y : X) : SetValuedOperator X Y :=
  fun x ↦ A (x - y)

/-- Applying the translation of `A` by `y` at `x` evaluates `A` at `x - y`. -/
@[simp] theorem translate_apply (A : SetValuedOperator X Y) (y x : X) :
    translate A y x = A (x - y) :=
  rfl

/-- Membership in the translation of a set-valued operator `A` by `y` at `x`
is equivalent to membership in `A` at `x - y`. -/
@[simp]
theorem mem_translate_iff (A : SetValuedOperator X Y) (y x : X) (u : Y) :
    u ∈ translate A y x ↔ u ∈ A (x - y) :=
  Iff.rfl

/-- The reversal of a set-valued operator sends `x` to the value of `A` at `-x`. -/
def reverse (A : SetValuedOperator X Y) : SetValuedOperator X Y :=
  fun x ↦ A (-x)

scoped postfix:max "ᵛ" => SetValuedOperator.reverse

/-- Applying the reversal of `A` at `x` evaluates `A` at `-x`. -/
@[simp] theorem reverse_apply (A : SetValuedOperator X Y) (x : X) :
    reverse A x = A (-x) :=
  rfl

/-- Membership in the reversal of a set-valued operator `A` at `x`
is equivalent to membership in `A` at `-x`. -/
@[simp]
theorem mem_reverse_iff (A : SetValuedOperator X Y) (x : X) (u : Y) :
    u ∈ reverse A x ↔ u ∈ A (-x) :=
  Iff.rfl

end SetValuedOperator
