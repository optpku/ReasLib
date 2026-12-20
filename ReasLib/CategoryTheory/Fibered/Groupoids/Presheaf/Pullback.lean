/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Sites.Presheaf.InverseImageIso
public import ReasLib.CategoryTheory.Fibered.Groupoids.UnderlyingFunctorIso

/-!
# Presheaf pullback isomorphisms for categories fibred in groupoids

A 2-morphism induces a contravariant isomorphism of presheaf inverse images,
compatible with identities, vertical composition, and bicategorical whiskering.
-/

@[expose] public section

open CategoryTheory Opposite

universe u v u' v' w

namespace CategoryTheory.FiberedCategoryOver.Groupoids

open scoped Bicategory
open ObjectProperty

variable {C : Type u} [Category.{v} C]
variable {X Y : FiberedCategoryOver.Groupoids C}

noncomputable section

/-- The presheaf inverse-image isomorphism `t^p : g^p ≅ f^p` assigned to a
2-morphism `t : f ⟶ g` of categories fibred in groupoids. -/
def presheafInverseImageIso {f g : X ⟶ Y} (t : f ⟶ g) :
    Functor.presheafInverseImage (toFunctor g) (Type w) ≅
      Functor.presheafInverseImage (toFunctor f) (Type w) :=
  Functor.presheafInverseImageIso (toFunctorIso (asIso t)) (Type w)

/-- Comparison of inverse image along a composite 1-morphism with inverse image
along the composite of the underlying total functors. -/
def presheafInverseImage_compIso {Z : FiberedCategoryOver.Groupoids C}
    (f : X ⟶ Y) (h : Y ⟶ Z) (A : Type w) [Category A] :
    Functor.presheafInverseImage (toFunctor (f ≫ h)) A ≅
      Functor.presheafInverseImage (toFunctor f ⋙ toFunctor h) A :=
  Functor.presheafInverseImageIso (FullSubbicategory.toFunctor.compIso f h) A

end

end CategoryTheory.FiberedCategoryOver.Groupoids
