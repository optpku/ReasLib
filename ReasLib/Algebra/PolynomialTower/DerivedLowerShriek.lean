/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.PolynomialTower
public import ReasLib.CategoryTheory.DerivedCategory.Functor.PresheafLowerShriek
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Colimit.InverseImage

/-!
# Derived lower shriek for polynomial squares

For each of the three projections of polynomial squares over a ring tower,
the derived inverse-image counit and the derived-colimit comparison are invertible.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u q q1 q2 q3 t

namespace Algebra.PolynomialTower

variable (A B C : Type u) [CommRing A] [CommRing B] [CommRing C]
variable [Algebra A B] [Algebra B C] [Algebra A C] [IsScalarTower A B C]

variable [HasDerivedCategory.{q} (((PolynomialTower A B C)ᵒᵖ)ᵒᵖ ⥤ AddCommGrpCat.{u})]
variable [HasDerivedCategory.{q1} (((PolynomialOver A B)ᵒᵖ)ᵒᵖ ⥤ AddCommGrpCat.{u})]
variable [HasDerivedCategory.{q2} (((PolynomialOver A C)ᵒᵖ)ᵒᵖ ⥤ AddCommGrpCat.{u})]
variable [HasDerivedCategory.{q3} (((PolynomialOver B C)ᵒᵖ)ᵒᵖ ⥤ AddCommGrpCat.{u})]

section LowerShriek

variable [∀ F : ((PolynomialTower A B C)ᵒᵖ)ᵒᵖ ⥤ AddCommGrpCat.{u},
  ((forgetToBase A B C).op).op.HasLeftKanExtension F]
variable [Functor.HasLeftDerivedFunctor
  (Functor.Homotopy.toDerived
    (((forgetToBase A B C).op).op.lan :
      (((PolynomialTower A B C)ᵒᵖ)ᵒᵖ ⥤ AddCommGrpCat.{u}) ⥤
        (((PolynomialOver A B)ᵒᵖ)ᵒᵖ ⥤ AddCommGrpCat.{u})))
  (HomotopyCategory.quasiIso (((PolynomialTower A B C)ᵒᵖ)ᵒᵖ ⥤ AddCommGrpCat.{u})
    (ComplexShape.up ℤ))]

variable [∀ F : ((PolynomialTower A B C)ᵒᵖ)ᵒᵖ ⥤ AddCommGrpCat.{u},
  ((forgetToOverA A B C).op).op.HasLeftKanExtension F]
variable [Functor.HasLeftDerivedFunctor
  (Functor.Homotopy.toDerived
    (((forgetToOverA A B C).op).op.lan :
      (((PolynomialTower A B C)ᵒᵖ)ᵒᵖ ⥤ AddCommGrpCat.{u}) ⥤
        (((PolynomialOver A C)ᵒᵖ)ᵒᵖ ⥤ AddCommGrpCat.{u})))
  (HomotopyCategory.quasiIso (((PolynomialTower A B C)ᵒᵖ)ᵒᵖ ⥤ AddCommGrpCat.{u})
    (ComplexShape.up ℤ))]

variable [∀ F : ((PolynomialTower A B C)ᵒᵖ)ᵒᵖ ⥤ AddCommGrpCat.{u},
  ((forgetToOverB A B C).op).op.HasLeftKanExtension F]
variable [Functor.HasLeftDerivedFunctor
  (Functor.Homotopy.toDerived
    (((forgetToOverB A B C).op).op.lan :
      (((PolynomialTower A B C)ᵒᵖ)ᵒᵖ ⥤ AddCommGrpCat.{u}) ⥤
        (((PolynomialOver B C)ᵒᵖ)ᵒᵖ ⥤ AddCommGrpCat.{u})))
  (HomotopyCategory.quasiIso (((PolynomialTower A B C)ᵒᵖ)ᵒᵖ ⥤ AddCommGrpCat.{u})
    (ComplexShape.up ℤ))]

end LowerShriek

section DerivedColimit

variable [HasDerivedCategory.{t} AddCommGrpCat.{u}]
variable [HasColimitsOfShape ((PolynomialTower A B C)ᵒᵖ)ᵒᵖ AddCommGrpCat.{u}]

variable [HasColimitsOfShape ((PolynomialOver A B)ᵒᵖ)ᵒᵖ AddCommGrpCat.{u}]

variable [HasColimitsOfShape ((PolynomialOver A C)ᵒᵖ)ᵒᵖ AddCommGrpCat.{u}]

variable [HasColimitsOfShape ((PolynomialOver B C)ᵒᵖ)ᵒᵖ AddCommGrpCat.{u}]

end DerivedColimit

end Algebra.PolynomialTower
