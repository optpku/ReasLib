/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Bicategory.DottedArrow.Factorization.RightFactor.Basic

/-!
# Pasting the lower triangle of a dotted arrow

Suppose a square has right edge `f ≫ g`. A middle filler with diagonal `d` gives a
comparison `z ≅ d ≫ g`, and a filler of the remaining square with diagonal `a` gives
`d ≅ a ≫ f`. This module defines the lower comparison for the outer diagonal `a`
by whiskering the second comparison with `g` and pasting with the first comparison
and the associator to obtain `z ≅ a ≫ (f ≫ g)`.
-/

@[expose] public section

open scoped CategoryTheory.Bicategory

universe w v u

namespace CategoryTheory

open Bicategory

namespace DottedArrow

variable {B : Type u} [Bicategory.{w, v} B]
variable {T X Y Z : B} {z : T ⟶ Z} {f : X ⟶ Y} {g : Y ⟶ Z}
variable (sq : Bicategory.PseudoPullbackCone z (f ≫ g))

section PasteFunctorImplementation

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace Implementation

/-- The lower-right comparison obtained by pasting a left-factor dotted arrow with d. -/
private def pasteRightIso
    (d : DottedArrow (Bicategory.PseudoPullbackCone.factorRight sq))
    (A : DottedArrow (leftFactorSquare sq d)) :
    z ≅ A.arrow ≫ (f ≫ g) :=
  d.right ≪≫ whiskerRightIso A.right g ≪≫ α_ A.arrow f g

end Implementation

end PasteFunctorImplementation

end DottedArrow

end CategoryTheory
