/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.Algebra.PolynomialTower.DerivedLowerShriek
import StacksCheckRecall

open CategoryTheory CategoryTheory.Limits Algebra

noncomputable section

universe u q q1 q2 q3 t

variable (A B C : Type u) [CommRing A] [CommRing B] [CommRing C]
variable [Algebra A B] [Algebra B C] [Algebra A C] [IsScalarTower A B C]

variable [HasDerivedCategory.{q} (((PolynomialTower A B C)ᵒᵖ)ᵒᵖ ⥤ AddCommGrpCat.{u})]
variable [HasDerivedCategory.{q1} (((PolynomialOver A B)ᵒᵖ)ᵒᵖ ⥤ AddCommGrpCat.{u})]
variable [HasDerivedCategory.{q2} (((PolynomialOver A C)ᵒᵖ)ᵒᵖ ⥤ AddCommGrpCat.{u})]
variable [HasDerivedCategory.{q3} (((PolynomialOver B C)ᵒᵖ)ᵒᵖ ⥤ AddCommGrpCat.{u})]

section LowerShriek

variable [∀ F : ((PolynomialTower A B C)ᵒᵖ)ᵒᵖ ⥤ AddCommGrpCat.{u},
  ((Algebra.PolynomialTower.forgetToBase A B C).op).op.HasLeftKanExtension F]
variable [Functor.HasLeftDerivedFunctor
  (Functor.Homotopy.toDerived
    (((Algebra.PolynomialTower.forgetToBase A B C).op).op.lan :
      (((PolynomialTower A B C)ᵒᵖ)ᵒᵖ ⥤ AddCommGrpCat.{u}) ⥤
        (((PolynomialOver A B)ᵒᵖ)ᵒᵖ ⥤ AddCommGrpCat.{u})))
  (HomotopyCategory.quasiIso (((PolynomialTower A B C)ᵒᵖ)ᵒᵖ ⥤ AddCommGrpCat.{u})
    (ComplexShape.up ℤ))]

variable [∀ F : ((PolynomialTower A B C)ᵒᵖ)ᵒᵖ ⥤ AddCommGrpCat.{u},
  ((Algebra.PolynomialTower.forgetToOverA A B C).op).op.HasLeftKanExtension F]
variable [Functor.HasLeftDerivedFunctor
  (Functor.Homotopy.toDerived
    (((Algebra.PolynomialTower.forgetToOverA A B C).op).op.lan :
      (((PolynomialTower A B C)ᵒᵖ)ᵒᵖ ⥤ AddCommGrpCat.{u}) ⥤
        (((PolynomialOver A C)ᵒᵖ)ᵒᵖ ⥤ AddCommGrpCat.{u})))
  (HomotopyCategory.quasiIso (((PolynomialTower A B C)ᵒᵖ)ᵒᵖ ⥤ AddCommGrpCat.{u})
    (ComplexShape.up ℤ))]

variable [∀ F : ((PolynomialTower A B C)ᵒᵖ)ᵒᵖ ⥤ AddCommGrpCat.{u},
  ((Algebra.PolynomialTower.forgetToOverB A B C).op).op.HasLeftKanExtension F]
variable [Functor.HasLeftDerivedFunctor
  (Functor.Homotopy.toDerived
    (((Algebra.PolynomialTower.forgetToOverB A B C).op).op.lan :
      (((PolynomialTower A B C)ᵒᵖ)ᵒᵖ ⥤ AddCommGrpCat.{u}) ⥤
        (((PolynomialOver B C)ᵒᵖ)ᵒᵖ ⥤ AddCommGrpCat.{u})))
  (HomotopyCategory.quasiIso (((PolynomialTower A B C)ᵒᵖ)ᵒᵖ ⥤ AddCommGrpCat.{u})
    (ComplexShape.up ℤ))]

/- Lemma 92.7.3. The canonical derived counits and derived-colimit comparisons
are invertible for all three projections of polynomial squares. -/

end LowerShriek

section DerivedColimit

variable [HasDerivedCategory.{t} AddCommGrpCat.{u}]
variable [HasColimitsOfShape ((PolynomialTower A B C)ᵒᵖ)ᵒᵖ AddCommGrpCat.{u}]

variable [HasColimitsOfShape ((PolynomialOver A B)ᵒᵖ)ᵒᵖ AddCommGrpCat.{u}]

variable [HasColimitsOfShape ((PolynomialOver A C)ᵒᵖ)ᵒᵖ AddCommGrpCat.{u}]

variable [HasColimitsOfShape ((PolynomialOver B C)ᵒᵖ)ᵒᵖ AddCommGrpCat.{u}]

end DerivedColimit
