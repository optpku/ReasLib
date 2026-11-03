/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.EssentialImage
public import ReasLib.AlgebraicGeometry.FormalDeformation.Smooth
public import ReasLib.CategoryTheory.Cofibered.InGroupoids

/-!
# Functorial properties of smooth morphisms of cofibered groupoids

Smooth morphisms of categories cofibered in groupoids over
`ArtinianLocalAlgCat Λ k` are closed under composition, cancel on the left of
an essentially surjective morphism, and are stable under 2-fibre-product
base change.
-/

@[expose] public section

open CategoryTheory
open CofiberedCategoryOver.Groupoids
open scoped BasedFunctor Bicategory

universe u v w

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]

namespace CategoryTheory.BasedFunctor

end CategoryTheory.BasedFunctor
