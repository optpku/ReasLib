/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Functor.OfSequence
public import Mathlib.CategoryTheory.MorphismProperty.Composition
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Morphism properties along sequential diagrams

This file promotes a property of every successor map in a sequential diagram to every map in
the diagram. The property is assumed to contain identities and be closed under composition.
-/

@[expose] public section

open CategoryTheory

universe v u

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C]

namespace OfSequence

end OfSequence

namespace OfOpSequence

end OfOpSequence

end CategoryTheory.Functor
