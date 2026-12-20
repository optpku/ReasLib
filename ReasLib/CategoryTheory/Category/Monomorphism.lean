/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Category.Basic

/-!
# Composition of monomorphisms

In any category, the composite of two monomorphisms is a monomorphism. Indeed,
an equality after composing with both morphisms can be cancelled first against
the second morphism and then against the first. `CategoryTheory.Mono.comp`
exposes this result using Mathlib's `CategoryTheory.mono_comp`.
-/

@[expose] public section

universe u v

namespace CategoryTheory.Mono

/-- The composition of two monomorphisms is a monomorphism. -/
theorem comp {C : Type u} [Category.{v} C] {X Y Z : C}
    (first : X ⟶ Y) (second : Y ⟶ Z) [Mono first] [Mono second] :
    Mono (first ≫ second) := CategoryTheory.mono_comp first second

end CategoryTheory.Mono
