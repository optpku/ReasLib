/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.MorphismProperty.Representable

/-!
# Base change for relatively representable morphisms

This module reexports Mathlib's theory of relative representability and of morphism properties
tested on represented pullbacks. It provides the pullback constructions for morphisms relatively
representable with respect to a functor, including stability of relative representability under
base change.
-/

@[expose] public section

namespace CategoryTheory

open Limits MorphismProperty

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

namespace Functor.relativelyRepresentable

variable {F : C ⥤ D}

end Functor.relativelyRepresentable

end CategoryTheory
