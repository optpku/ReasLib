/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Sites.Descent.IsPrestack

/-!
# Basic pullback API for Hom morphisms

This module extends mathlib's `Pseudofunctor.LocallyDiscreteOpToCat.pullHom` with
universe-polymorphic algebraic and proof-irrelevance interfaces used in descent arguments.
-/

@[expose] public section

universe u v uX vX

namespace CategoryTheory

open Opposite
open scoped CategoryTheory.Bicategory

variable {C : Type u} [Category.{v} C]

namespace Pseudofunctor.LocallyDiscreteOpToCat

variable {F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{vX, uX}}

end Pseudofunctor.LocallyDiscreteOpToCat

end CategoryTheory
