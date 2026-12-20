/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.Endofunctor.Iteration.Positive
public import ReasLib.CategoryTheory.Center.Whiskering

/-!
# Central actions on positive endofunctor iterates

This leaf inserts a categorical central endomorphism at a chosen position of a positive
endofunctor iterate and bundles the resulting action as a monoid homomorphism.
-/

@[expose] public section

open CategoryTheory
open scoped CategoryTheory.IteratedEndofunctor

universe v u

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]

namespace IteratedEndofunctor

/-- Insert a central endomorphism between the two positive-iterate blocks selected by `j`.  This
is the formal version of the horizontal composite `1 ⋆ z ⋆ 1`. -/
@[stacks 0G5S "a central endomorphism inserted in a positive iterate"]
def centerAt (Y : C ⥤ C) (z : CatCenter C) (n : ℕ) (j : Fin (n + 1)) :
    Y ⁺⦋n + 1⦌ ⟶ Y ⁺⦋n + 1⦌ :=
  (splitIso Y n j).hom ≫
    Functor.whiskerLeft (Y ⁺⦋n - j.1⦌)
      ((Functor.leftUnitor (Y ⁺⦋j.1⦌)).inv ≫
        Functor.whiskerRight (End.asHom z) (Y ⁺⦋j.1⦌) ≫
        (Functor.leftUnitor (Y ⁺⦋j.1⦌)).hom) ≫
    (splitIso Y n j).inv

end IteratedEndofunctor

end CategoryTheory
