/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic
public import Mathlib.CategoryTheory.Limits.Yoneda
public import Mathlib.CategoryTheory.MorphismProperty.Representable

/-!
# Relative representability of Yoneda maps of schemes over a base

A morphism `X ⟶ Y` of schemes over `S` induces a relatively representable map
of the presheaves represented by `X` and `Y` on the category of schemes over `S`.
Given a test scheme `T` over `S` and a map `T ⟶ Y`, the pullback of presheaves
along the corresponding map from the presheaf represented by `T` is represented by
the scheme fiber product of `T` and `X` over `Y`.
-/

@[expose] public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry

/-- The Yoneda map induced by a morphism of schemes over a base is relatively
representable. -/
theorem yonedaMap_relativelyRepresentable {S : Scheme.{u}} {X Y : Over S} (f : X ⟶ Y) :
    yoneda.relativelyRepresentable (yoneda.map f) :=
  CategoryTheory.Functor.relativelyRepresentable.map yoneda f

end AlgebraicGeometry
