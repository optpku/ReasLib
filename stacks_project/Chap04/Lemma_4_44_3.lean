/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.DottedArrow.Factorization.Pasting
import StacksCheckRecall

@[expose] public section

open scoped CategoryTheory.Bicategory

universe w v u

namespace CategoryTheory

open Bicategory

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.IsLocallyGroupoid B]
variable {S T X Y Z : B}
variable (x : S ⟶ X) (j : S ⟶ T) (f : X ⟶ Y) (g : Y ⟶ Z) (z : T ⟶ Z)
variable (γ : j ≫ z ≅ x ≫ f ≫ g)
variable {T' X' Y' Z' : B} {z' : T' ⟶ Z'} {f' : X' ⟶ Y'} {g' : Y' ⟶ Z'}
variable (sq : Bicategory.PseudoPullbackCone z' (f' ≫ g'))
variable (d : DottedArrow (Bicategory.PseudoPullbackCone.factorRight sq))

/- Lemma 4.44.3 (1): the category of outer dotted arrows is equivalent to its canonical
mapping-path factorization category. -/

/- Lemma 4.44.3 (2): the canonical mapping-path projection is fibred in groupoids. -/

/- Lemma 4.44.3 (3): the canonical comparison from dotted arrows for the corresponding left
square to the factorization fibre is an isomorphism of categories. -/

end CategoryTheory
