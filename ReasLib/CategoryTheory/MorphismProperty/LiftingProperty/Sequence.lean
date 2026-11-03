/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Functor.OfSequence
public import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty
public import Mathlib.Tactic.CrossRefAttribute

/-!
@stack 08NQ

# Right lifting properties and inverse sequences

A right lifting property is stable under every projection from the inverse limit of a countable
tower whose transition maps all have that lifting property.
-/

@[expose] public section

open CategoryTheory.Limits Opposite

universe v u

namespace CategoryTheory.MorphismProperty

variable {C : Type u} [Category.{v} C]

end CategoryTheory.MorphismProperty
