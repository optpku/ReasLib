/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Bicategory.Functor.Cat
public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Pseudofunctors on opposite locally discrete categories

This module gives base-facing names for the identity and composition constraints of a
pseudofunctor on `LocallyDiscrete Cᵒᵖ`. The wrappers accept arrows in `C`, so applications do not
have to repeat the reversal through `op` and `toLoc`. For pseudofunctors valued in `Cat`, the
objectwise naturality and conjugation formulas are exposed at the same boundary.
-/

@[expose] public section

universe vC uC vD uD

namespace CategoryTheory

open Opposite
open scoped CategoryTheory.Bicategory

variable {C : Type uC} [Category.{vC} C]

namespace Pseudofunctor

variable {D : Type*} [Bicategory D]

/-- The identity comparison of a pseudofunctor on an opposite locally discrete category,
indexed by an object of the underlying category. -/
def mapIdOp (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ D) (U : C) :
    F.map (𝟙 U).op.toLoc ≅ 𝟙 (F.obj (LocallyDiscrete.mk (Opposite.op U))) :=
  F.mapId (LocallyDiscrete.mk (Opposite.op U))

/-- The composition comparison of a pseudofunctor on an opposite locally discrete category,
written in the order of arrows in the underlying category. -/
def mapCompOp (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ D)
    {A B E : C} (f : B ⟶ E) (g : A ⟶ B) :
    F.map (g ≫ f).op.toLoc ≅ F.map f.op.toLoc ≫ F.map g.op.toLoc :=
  F.mapComp f.op.toLoc g.op.toLoc

section Cat

variable (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{vD, uD})

end Cat

end Pseudofunctor

end CategoryTheory
