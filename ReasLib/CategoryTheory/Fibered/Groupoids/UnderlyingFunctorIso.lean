/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Fibered.BasedCategory.Pseudofunctor
public import ReasLib.CategoryTheory.Fibered.Groupoids.Hom.TwoCell
public import ReasLib.CategoryTheory.Fibered.Groupoids.Hom.Equivalence

/-!
# Underlying functor isomorphisms

An isomorphism between morphisms of categories fibred in groupoids induces the corresponding
natural isomorphism between their total-category functors.
-/

@[expose] public section

universe v u

namespace CategoryTheory.FiberedCategoryOver.Groupoids

variable {C : Type u} [Category.{v} C]
variable {X Y : FiberedCategoryOver.Groupoids C}

/-- The natural isomorphism between underlying total-category functors induced by an
isomorphism of morphisms of categories fibred in groupoids. -/
def toFunctorIso {F G : X ⟶ Y} (e : F ≅ G) :
    toFunctor F ≅ toFunctor G :=
  Pseudofunctor.mapToFunctorIso (toBased C).toPseudofunctor e

end CategoryTheory.FiberedCategoryOver.Groupoids
