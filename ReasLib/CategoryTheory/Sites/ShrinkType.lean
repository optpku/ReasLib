/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.ConcreteCategory.Basic
public import Mathlib.CategoryTheory.Sites.LocallyBijective
public import Mathlib.CategoryTheory.Sites.PreservesSheafification
public import Mathlib.CategoryTheory.UnivLE
public import Mathlib.Logic.Small.Basic

/-!
# Universe-shrinking for type-valued sheaves

This file owns the concrete `Shrink` model of a universe of types and its
interaction with local properties of presheaf morphisms.  It is intentionally
independent of any particular Chapter 7 argument.
-/

@[expose] public section

open CategoryTheory

universe t w u v

namespace CategoryTheory.Sites

/-- Transport a morphism of `Type t` through the `Shrink.{w}` equivalences. -/
@[implicit_reducible]
noncomputable def typeShrinkMap
    [UnivLE.{t, w}] {X Y : Type t} (f : X ⟶ Y) :
    Shrink.{w} X → Shrink.{w} Y :=
  fun x => equivShrink Y (f ((equivShrink X).symm x))

/-- The hom type used to view `Type t` concretely in the smaller universe
`Type w`. -/
@[implicit_reducible]
noncomputable def shrinkHom
    [UnivLE.{t, w}] (X Y : Type t) : Type w :=
  Shrink.{w} X → Shrink.{w} Y

/-- Convert a morphism of shrink carriers back to a map of the original types. -/
@[implicit_reducible]
noncomputable def shrinkHomToFunction
    [UnivLE.{t, w}] {X Y : Type t} (f : shrinkHom.{t, w} X Y) : X ⟶ Y :=
  TypeCat.ofHom fun x => (equivShrink Y).symm (f (equivShrink X x))

end CategoryTheory.Sites
