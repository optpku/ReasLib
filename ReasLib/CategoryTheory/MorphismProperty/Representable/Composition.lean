/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.MorphismProperty.Representable

/-!
# Composition of relatively representable morphisms

For a functor `F : C ⥤ D`, the composite of two morphisms in `D` that are
relatively representable with respect to `F` is again relatively representable
with respect to `F`. This file exposes that closure property as
`Functor.relativelyRepresentable.comp_mem`.
-/

@[expose] public section

namespace CategoryTheory

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

namespace Functor.relativelyRepresentable

variable {F : C ⥤ D}

/-- The composite of two relatively representable morphisms is relatively representable. -/
theorem comp_mem {X Y Z : D} (first : X ⟶ Y) (second : Y ⟶ Z)
    (hfirst : F.relativelyRepresentable first) (hsecond : F.relativelyRepresentable second) :
    F.relativelyRepresentable (first ≫ second) :=
  MorphismProperty.comp_mem F.relativelyRepresentable first second hfirst hsecond

end Functor.relativelyRepresentable

end CategoryTheory
