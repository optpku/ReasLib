/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.CellReplacement.Functorial
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Induced.Cochain
public import Mathlib.CategoryTheory.Functor.Derived.LeftDerived

/-! # Left-derived functors from the specified sheaf-cell replacement

The input functor is evaluated on the existing actual cell replacement. Its quasi-isomorphism
inversion law is explicit. Every terminal-extension map uses the specified augmentation and
native localization; there is no selection of resolutions or universal witnesses.
-/

@[expose] public section
open CategoryTheory CategoryTheory.Limits
noncomputable section
universe w uC vC uD vD wR wD

namespace CategoryTheory.Functor.CellModel

variable {C : Type uC} [Category.{vC} C] {J : GrothendieckTopology C}
variable {R : Sheaf J RingCat.{w}}
variable [HasSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable [HasDerivedCategory.{wR} (SheafOfModules.{w} R)]
variable {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
variable (F : SheafOfModules.{w} R ⥤ D) [F.Additive]

/-- The given functor applied degreewise, before replacing the input. -/
def ordinaryCochain : CochainComplex (SheafOfModules.{w} R) ℤ ⥤ DerivedCategory D :=
  F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q

/-- Any homotopy extension comparison pulls back along the actual quotient comparison. -/
def extensionCochainComparison (G : DerivedCategory (SheafOfModules.{w} R) ⥤ DerivedCategory D)
    (β : DerivedCategory.Qh ⋙ G ⟶ Functor.Homotopy.toDerived F) :
    DerivedCategory.Q ⋙ G ⟶ ordinaryCochain F :=
  (Functor.isoWhiskerRight (DerivedCategory.quotientCompQhIso (SheafOfModules.{w} R)) G).inv ≫
    (Functor.associator (HomotopyCategory.quotient (SheafOfModules.{w} R) (ComplexShape.up ℤ))
      DerivedCategory.Qh G).inv ≫
    Functor.whiskerLeft (HomotopyCategory.quotient (SheafOfModules.{w} R) (ComplexShape.up ℤ)) β ≫
    (Functor.Homotopy.cochainIso F).hom

end CategoryTheory.Functor.CellModel
