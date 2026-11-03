/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.Limits.PseudoPullback.Cone
public import ReasLib.CategoryTheory.Bicategory.Square

@[expose] public section

open scoped CategoryTheory.Bicategory

universe w v u

namespace CategoryTheory

open Bicategory

namespace Bicategory.PseudoPullbackCone

variable {B : Type u} [Bicategory.{w, v} B]
variable {T X' Y' X Y : B} {y : T ⟶ Y'} {p : X' ⟶ Y'}
variable (S : Bicategory.PseudoPullbackCone y p)
variable {q : X' ⟶ X} {g : Y' ⟶ Y} {f : X ⟶ Y}

/-- Postcomposing a `2`-commutative square with a right square gives the outer rectangle. -/
def postcompose (φ : p ≫ g ≅ q ≫ f) :
    Bicategory.PseudoPullbackCone (y ≫ g) f where
  pt := S.pt
  fst := S.fst
  snd := S.snd ≫ q
  iso := pasteSquareIso S.iso φ

end Bicategory.PseudoPullbackCone

end CategoryTheory
