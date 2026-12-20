/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.DerivedCategory.Functor.KInjectiveModel
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Induced.Cochain

/-! # The K-injective universal model on the homotopy category

The unit descends the specified cochain unit through the native homotopy quotient.
Universal maps are the same actual cochain-model extension maps, with their input
comparison transported through the native quotient factorization isomorphisms.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe w uC vC uD vD wC wD

namespace CategoryTheory.Functor.KInjectiveModel.Homotopy

variable {C : Type uC} [Category.{vC} C] [Abelian C]
variable {D : Type uD} [Category.{vD} D] [Abelian D]
variable [HasDerivedCategory.{wD} D]
variable (F : C ⥤ D) [F.Additive]

variable [IsGrothendieckAbelian.{w} C] [HasDerivedCategory.{wC} C]

/-- A homotopy-source extension supplies a cochain-source extension through native comparisons. -/
def extensionOnCochains
    (G : DerivedCategory C ⥤ DerivedCategory D)
    (β : Functor.Homotopy.toDerived F ⟶ DerivedCategory.Qh ⋙ G) :
    ordinaryCochain F ⟶ DerivedCategory.Q ⋙ G :=
  (Functor.Homotopy.cochainIso F).inv ≫
    whiskerLeft (HomotopyCategory.quotient C (ComplexShape.up ℤ)) β ≫
    (Functor.associator _ _ _).inv ≫
    (isoWhiskerRight (DerivedCategory.quotientCompQhIso C) G).hom

end CategoryTheory.Functor.KInjectiveModel.Homotopy
