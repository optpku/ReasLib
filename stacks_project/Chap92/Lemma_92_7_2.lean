/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.PolynomialSite.DerivedLowerShriek
public import ReasLib.Algebra.PolynomialTower.LowerShriek
import StacksCheckRecall

/-!
# Derived and underived lower shriek when the top algebra is polynomial

For a compatible ring tower with polynomial top algebra, the derived lower
shriek after inverse image, the derived lower shriek on the polynomial site,
and the ordinary lower shriek placed in degree zero are identified.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open Algebra
open scoped CategoryTheory

universe u q q' t

section PolynomialSite

variable (B C : Type u) [CommRing B] [CommRing C]
variable [Algebra B C] [IsPolynomial B C]
variable [HasColimitsOfShape (PolynomialSite B C)ᵒᵖ AddCommGrpCat.{u}]
variable [HasDerivedCategory.{t} AddCommGrpCat.{u}]
variable [HasDerivedCategory.{q} ((PolynomialSite B C)ᵒᵖ ⥤ AddCommGrpCat.{u})]

/- Lemma 92.7.2 (2). The derived lower shriek agrees with ordinary lower shriek. -/

end PolynomialSite

section PolynomialTower

variable (A B C : Type u) [CommRing A] [CommRing B] [CommRing C]
variable [Algebra A B] [Algebra B C] [Algebra A C] [IsScalarTower A B C]
variable [IsPolynomial B C]

variable [HasColimitsOfShape (PolynomialSite B C)ᵒᵖ AddCommGrpCat.{u}]
variable [HasColimitsOfShape ((PolynomialTower A B C)ᵒᵖ)ᵒᵖ AddCommGrpCat.{u}]
variable [HasDerivedCategory.{t} AddCommGrpCat.{u}]
variable [HasDerivedCategory.{q} ((PolynomialSite B C)ᵒᵖ ⥤ AddCommGrpCat.{u})]
variable [HasDerivedCategory.{q'} (((PolynomialTower A B C)ᵒᵖ)ᵒᵖ ⥤ AddCommGrpCat.{u})]

/- Lemma 92.7.2 (1). Inverse image along the tensor projection preserves derived lower shriek. -/

end PolynomialTower
