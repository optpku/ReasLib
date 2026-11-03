/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.MorphismProperty.Representable
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Relative representability for the identity functor

For the identity functor, relative representability is exactly existence of
pullbacks along the given morphism.  This file exposes that change of
presentation without registering either direction as a typeclass instance.
-/

@[expose] public section

universe u v

namespace CategoryTheory

open Limits

variable {C : Type u} [Category.{v} C]

namespace Functor.relativelyRepresentable

end Functor.relativelyRepresentable

end CategoryTheory
