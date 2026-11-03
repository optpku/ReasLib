/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Functor.Flat

/-!
# Representably flat and coflat functors

This module exposes symmetric proposition-valued views of Mathlib's canonical
`RepresentablyFlat` and `RepresentablyCoflat` classes.
-/

@[expose] public section

universe u₁ u₂ v₁ v₂

namespace CategoryTheory

variable {C : Type u₁} [Category.{v₁} C]

variable {D : Type u₂} [Category.{v₂} D] (u : C ⥤ D)

namespace StructuredArrow

end StructuredArrow

end CategoryTheory
