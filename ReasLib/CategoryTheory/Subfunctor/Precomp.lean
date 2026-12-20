/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.CategoryTheory.Subfunctor.Basic
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Precomposition of subfunctors

A subfunctor of a type-valued functor restricts canonically along any functor into its source
category. This file owns that general construction and its objectwise API.
-/

@[expose] public section

universe u₁ v₁ u₂ v₂ w

namespace CategoryTheory.Subfunctor

variable {C : Type u₁} [Category.{v₁} C]
variable {D : Type u₂} [Category.{v₂} D]

/-- Precompose a subfunctor with a functor into the source category of its ambient functor. -/
@[stacks 01JK "subfunctor precomposition"]
def precomp {F : C ⥤ Type w} (H : Subfunctor F) (G : D ⥤ C) :
    Subfunctor (G ⋙ F) where
  obj X := H.obj (G.obj X)
  map f := H.map (G.map f)

end CategoryTheory.Subfunctor
