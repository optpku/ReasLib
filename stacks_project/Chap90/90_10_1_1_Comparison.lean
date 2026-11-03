/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Cofibered.PushforwardComparison

/-!
# Comparison of fibre categories along a commuting square

A cleavage of `p.op` turns a commuting square in the base into a 2-commutative square of fibre
categories. The induced functor into the 2-fibre product is `fiberComparison`.
-/

@[expose] public section

open CategoryTheory Limits CategoricalPullback Opposite
open scoped CategoricalPullback

universe u v uF vF

variable {C : Type u} [Category.{v} C]
variable {F : Type uF} [Category.{vF} F]

open CategoryTheory.Functor

variable (p : F ⥤ C) (χ : p.op.Cleavage)

section Composition

variable {U V W : C} (f : U ⟶ V) (g : V ⟶ W)

end Composition

section Congruence

variable {U V : C} {f g : U ⟶ V} (h : f = g)

end Congruence

section Square

variable {A A1 A2 P : C} {f1 : A1 ⟶ A} {f2 : A2 ⟶ A}
  {π1 : P ⟶ A1} {π2 : P ⟶ A2} (hw : π1 ≫ f1 = π2 ≫ f2) (y : p.Fiber P)

end Square
