/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Bicategory.DottedArrow.Construction
public import ReasLib.CategoryTheory.Bicategory.Limits.PseudoPullback.Factorization
public import ReasLib.CategoryTheory.Functor.MappingPath

/-!
# Factoring the right edge of a dotted-arrow square

When the right edge of a square is `f ≫ g`, composing an outer diagonal with `f`
gives the diagonal for the square with right edge `g`. The two comparison
2-isomorphisms for that composite are obtained by whiskering and reassociating.

Given a filler of the square with right edge `g`, `DottedArrow.leftFactorSquare`
forms the remaining square with right edge `f`. Its bottom edge is the chosen
diagonal, and its square comparison is the chosen filler’s upper triangle.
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

section FactorRightFunctorImplementation

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace Implementation

/-- The upper-left comparison after factoring the right edge of a dotted-arrow square. -/
private def factorRightLeftIso (A : DottedArrow sq) :
    sq.fst ≫ (A.arrow ≫ f) ≅ sq.snd ≫ f :=
  (α_ sq.fst A.arrow f).symm ≪≫ whiskerRightIso A.left f

/-- The lower-right comparison after factoring the right edge of a dotted-arrow square. -/
private def factorRightRightIso (A : DottedArrow sq) :
    z ≅ (A.arrow ≫ f) ≫ g :=
  A.right ≪≫ (α_ A.arrow f g).symm

end Implementation

end FactorRightFunctorImplementation

/-- The left square determined by a fixed dotted arrow in the factored middle square

                              sq.snd
                    sq.pt ───────────────────────▶ X
                      │                            │
               sq.fst │                            │ f
                      ▼                            ▼
                      T ─────────────────────────▶ Y
                                  d.arrow

with comparison d.left. -/
def leftFactorSquare
    (d : DottedArrow (Bicategory.PseudoPullbackCone.factorRight sq)) :
    Bicategory.PseudoPullbackCone d.arrow f where
  pt := sq.pt
  fst := sq.fst
  snd := sq.snd
  iso := d.left

namespace Factorization

end Factorization

end DottedArrow

end CategoryTheory
