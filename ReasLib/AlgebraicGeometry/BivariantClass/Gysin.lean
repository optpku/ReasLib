/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.MorphismProperty.Factorization

/-!
# The Gysin factorization property

For a morphism between schemes over a fixed base, `HasGysinMap` means that
it factors over the base as an immersion followed by a smooth morphism.
Both properties are tested on the underlying scheme morphisms.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.BivariantClass

/-- A morphism of schemes over a base has a Gysin map when it factors as an immersion
followed by a smooth morphism. -/
def HasGysinMap {S : Scheme.{u}} {X Y : Over S} (f : X ⟶ Y) : Prop :=
  MorphismProperty.comp
    (MorphismProperty.inverseImage (@IsImmersion : MorphismProperty Scheme.{u}) (Over.forget S))
    (MorphismProperty.inverseImage (@Smooth : MorphismProperty Scheme.{u}) (Over.forget S)) f

namespace HasGysinMap

end HasGysinMap

end AlgebraicGeometry.BivariantClass
