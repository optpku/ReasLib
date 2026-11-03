/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.PolynomialTower
public import ReasLib.Algebra.PolynomialSite.DerivedLowerShriek
public import ReasLib.CategoryTheory.Sites.Presheaf.InverseImage

/-!
# Derived lower shriek along polynomial towers

For a polynomial top algebra, tensor base change compares derived colimits on
the polynomial tower site and the polynomial site over the middle ring.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open Algebra
open scoped CategoryTheory

universe u q q' t

namespace Algebra.PolynomialTower

variable (A B C : Type u) [CommRing A] [CommRing B] [CommRing C]
variable [Algebra A B] [Algebra B C] [Algebra A C] [IsScalarTower A B C]
variable [IsPolynomial B C]

variable [HasColimitsOfShape (PolynomialSite B C)ᵒᵖ AddCommGrpCat.{u}]
variable [HasColimitsOfShape ((PolynomialTower A B C)ᵒᵖ)ᵒᵖ AddCommGrpCat.{u}]
variable [HasDerivedCategory.{t} AddCommGrpCat.{u}]
variable [HasDerivedCategory.{q} ((PolynomialSite B C)ᵒᵖ ⥤ AddCommGrpCat.{u})]
variable [HasDerivedCategory.{q'} (((PolynomialTower A B C)ᵒᵖ)ᵒᵖ ⥤ AddCommGrpCat.{u})]

end Algebra.PolynomialTower
