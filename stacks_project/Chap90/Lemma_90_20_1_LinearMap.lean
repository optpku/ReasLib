/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalDeformation.InfinitesimalAutomorphisms.Unpointed
public import ReasLib.AlgebraicGeometry.FormalDeformation.DeformationCategory.TwoFibreProduct
public import ReasLib.AlgebraicGeometry.FormalDeformation.DeformationCategory.ExactSequence

/-!
# Infinitesimal linear maps and source compatibility

The unpointed infinitesimal maps and the two-fibre-product sequence are
provided by their mathematical owners.
-/

@[expose] public section

open CategoryTheory ArtinianLocalAlgCat Functor BasedCategory
open scoped Bicategory BasedFunctor

universe u v w

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]

namespace CategoryTheory.CofiberedCategoryOver.Groupoids

end CategoryTheory.CofiberedCategoryOver.Groupoids

variable {X Y : Type v} [Category.{w} X] [Category.{w} Y]

