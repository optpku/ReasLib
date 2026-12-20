/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.Fibered.Groupoids.Hom.OneCell
public import ReasLib.CategoryTheory.Bicategory.InducedBicategory.Iso
import Mathlib.Tactic.CrossRefAttribute

/-!
# Equivalences of groupoid-fibred morphisms

Underlying based-functor isomorphisms and their induced owner-level lifts.
-/

@[expose] public section

universe u v w vS

namespace CategoryTheory

open Bicategory
open BasedFunctor
open BasedCategory
open scoped Bicategory

variable {C : Type u} [Category.{v} C]

namespace FiberedCategoryOver.Groupoids

variable {X Y : FiberedCategoryOver.Groupoids C}

/-- Forget an isomorphism of groupoid-fibred morphisms to the corresponding isomorphism of
underlying based functors. -/
def toBasedFunctorIso {F G : X ⟶ Y} (e : F ≅ G) :
    toBasedFunctor F ≅ toBasedFunctor G :=
  ((toBased C).mapFunctor X Y).mapIso e

/-- Lift an isomorphism of underlying based functors to an isomorphism of groupoid-fibred
morphisms. The full-subbicategory membership contributes no additional `2`-cell data. -/
@[stacks 04Z4 "lift a based-functor isomorphism for groupoid-fibred categories"]
def BasedFunctorIso.lift {F G : X ⟶ Y}
    (e : toBasedFunctor F ≅ toBasedFunctor G) : F ≅ G :=
  Bicategory.InducedBicategory.isoMk e

end FiberedCategoryOver.Groupoids

end CategoryTheory
