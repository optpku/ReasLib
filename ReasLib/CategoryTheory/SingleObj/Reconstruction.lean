/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.SingleObj
import Mathlib.Tactic.CrossRefAttribute

/-!
# Reconstruction of one-object categories

This module identifies any category with a subsingleton object type with the one-object category
of the endomorphism monoid of a chosen object.
-/

@[expose] public section

open CategoryTheory

universe v u

namespace CategoryTheory

namespace SingleObj.Reconstruction

/-- A morphism in a category with subsingleton object type, transported to an endomorphism of
the chosen object `c`. -/
def toMap
    {C : Type u} [Category.{v} C] [Subsingleton C] (c : C)
    {X Y : C} (f : X ⟶ Y) : End c :=
  End.of (eqToHom (Subsingleton.elim c X) ≫ f ≫ eqToHom (Subsingleton.elim Y c))

namespace unitIsoApp

end unitIsoApp

namespace counitIsoApp

end counitIsoApp

namespace equivalence

end equivalence

end SingleObj.Reconstruction

end CategoryTheory
