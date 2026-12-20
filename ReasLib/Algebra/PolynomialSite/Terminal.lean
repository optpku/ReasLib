/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.PolynomialSite
public import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal

/-!
# Terminal identity objects for polynomial algebras

For a polynomial algebra, the identity augmentation is terminal in the polynomial
over-category and in the presheaf indexing category of its opposite site.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open Opposite

noncomputable section

universe u

namespace Algebra.PolynomialOver

variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B] [IsPolynomial A B]

/-- The identity object `B ⟶ B` in the category of polynomial `A`-algebra maps to `B`. -/
def idObj : PolynomialOver A B where
  obj := Over.mk (𝟙 (CommAlgCat.of A B))
  property := (inferInstance : IsPolynomial A B)

/-- The unique morphism from an object `X` of `PolynomialOver A B` to the identity object,
given by the structure map of `X`. -/
def idHom {X : PolynomialOver A B} : X ⟶ idObj A B :=
  ObjectProperty.homMk (Over.homMk X.obj.hom (Category.comp_id X.obj.hom))

end Algebra.PolynomialOver

namespace Algebra.PolynomialSite

variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B] [IsPolynomial A B]

/-- The identity object `B ⟶ B` as an object of the opposite polynomial site. -/
def idObj : PolynomialSite A B :=
  op (PolynomialOver.idObj A B)

/-- The identity object `B ⟶ B` in the presheaf indexing category
`(PolynomialSite A B)ᵒᵖ`. -/
def evalObj : (PolynomialSite A B)ᵒᵖ :=
  op (idObj A B)

end Algebra.PolynomialSite
