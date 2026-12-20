/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Scheme

/-!
# Presheaves on schemes

`AlgebraicGeometry.Scheme.Presheaf` is the type of set-valued contravariant functors
on schemes. A morphism of schemes induces a restriction map from the sections on its
target to the sections on its source.
-/

@[expose] public section

universe u

namespace AlgebraicGeometry.Scheme

/-- Contravariant set-valued functors on schemes. -/
abbrev Presheaf : Type (u + 1) :=
  CategoryTheory.Functor AlgebraicGeometry.Scheme.{u}ᵒᵖ (Type u)

end AlgebraicGeometry.Scheme
