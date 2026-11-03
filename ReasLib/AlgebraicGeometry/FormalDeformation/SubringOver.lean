/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import ReasLib.CategoryTheory.Fibered.InGroupoids.Basic
public import ReasLib.AlgebraicGeometry.FormalDeformation.ArtinianLocal

/-!
# Subring-over categories of a functor to `ArtinianLocalAlgCat`

For `p : F ⥤ ArtinianLocalAlgCat Λ k` and an object `x` of `F`, the category `S_x` is
the full subcategory of `Over x` on arrows `x' ⟶ x` whose image under `p` is injective
on underlying `Λ`-algebra maps. An object is minimal when every incoming morphism of
`S_x` is an isomorphism.
-/

@[expose] public section

open CategoryTheory

universe u v w

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]
variable {F : Type v} [Category.{w} F]

namespace CategoryTheory.Functor

namespace SubringOver

end SubringOver

end CategoryTheory.Functor
