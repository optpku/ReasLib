/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Bicategory.Limits.PseudoPullback.Cone

/-!
# Factoring the right edge of a pseudo-pullback cone

In a bicategory, a pseudo-pullback cone over `z : T ⟶ Z` and a composite
`f ≫ g` with `f : X ⟶ Y` and `g : Y ⟶ Z` gives a cone over `z` and `g`.
`CategoryTheory.Bicategory.PseudoPullbackCone.factorRight` keeps the cone point and the
leg to `T`, composes the leg to `X` with `f`, and uses the inverse associator to
rebracket the comparison isomorphism.
-/

@[expose] public section

open scoped CategoryTheory.Bicategory

universe w v u

namespace CategoryTheory

open Bicategory

namespace Bicategory.PseudoPullbackCone

variable {B : Type u} [Bicategory.{w, v} B]
variable {T X Y Z : B} {z : T ⟶ Z} {f : X ⟶ Y} {g : Y ⟶ Z}

/-- Factor the right edge f ≫ g of a 2-commutative square, retaining the right-hand square

                         sq.snd ≫ f
                 sq.pt ─────────────────────────▶ Y
                    │                              │
             sq.fst │                              │ g
                    ▼                              ▼
                    T ───────────────────────────▶ Z
                                  z

and absorbing the associator into its comparison isomorphism. -/
def factorRight (sq : Bicategory.PseudoPullbackCone z (f ≫ g)) :
    Bicategory.PseudoPullbackCone z g where
  pt := sq.pt
  fst := sq.fst
  snd := sq.snd ≫ f
  iso := sq.iso ≪≫ (α_ sq.snd f g).symm

end Bicategory.PseudoPullbackCone

end CategoryTheory
