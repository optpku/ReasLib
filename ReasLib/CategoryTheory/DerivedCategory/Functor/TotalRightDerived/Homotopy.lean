/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.DerivedCategory.Functor.Induced.Cochain
public import ReasLib.CategoryTheory.Functor.Derived.Naturality.Right
public import Mathlib.CategoryTheory.Functor.Derived.RightDerived
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Total Right Derived Functors from the Homotopy Category

This file owns the construction-neutral unbounded total right derived functor, its homotopy- and
cochain-level units, and the corresponding universal-property statements.  It assumes only the
canonical `HasRightDerivedFunctor` instance and does not require K-injective resolutions.
-/

open CategoryTheory
open ComplexShape

noncomputable section

universe uA vA wA uB vB wB

namespace CategoryTheory.Functor.RightDerived.Homotopy

variable {A : Type uA} [Category.{vA} A] [Abelian A] [HasDerivedCategory.{wA} A]
variable {B : Type uB} [Category.{vB} B] [Abelian B] [HasDerivedCategory.{wB} B]

/-- The total right derived functor of an additive functor, using its canonical functor from the
homotopy category to the target derived category. -/
@[stacks 05S9]
abbrev functor (F : A ⥤ B) [F.Additive]
    [(Functor.Homotopy.toDerived F).HasRightDerivedFunctor
      (HomotopyCategory.quasiIso A (up ℤ))] :
    DerivedCategory A ⥤ DerivedCategory B :=
  (Functor.Homotopy.toDerived F).totalRightDerived
    (DerivedCategory.Qh : HomotopyCategory A (up ℤ) ⥤ DerivedCategory A)
    (HomotopyCategory.quasiIso A (up ℤ))

/-- The canonical unit from the homotopy-to-derived functor to its total right derived functor. -/
@[stacks 05S9]
noncomputable abbrev unit (F : A ⥤ B) [F.Additive]
    [(Functor.Homotopy.toDerived F).HasRightDerivedFunctor
      (HomotopyCategory.quasiIso A (up ℤ))] :
    Functor.Homotopy.toDerived F ⟶
      (DerivedCategory.Qh : HomotopyCategory A (up ℤ) ⥤ DerivedCategory A) ⋙ functor F :=
  (Functor.Homotopy.toDerived F).totalRightDerivedUnit
    (DerivedCategory.Qh : HomotopyCategory A (up ℤ) ⥤ DerivedCategory A)
    (HomotopyCategory.quasiIso A (up ℤ))

/-- The cochain-level unit comparing termwise application with the total right derived functor. -/
@[stacks 05S9]
noncomputable def cochainUnit (F : A ⥤ B) [F.Additive]
    [(Functor.Homotopy.toDerived F).HasRightDerivedFunctor
      (HomotopyCategory.quasiIso A (up ℤ))] :
    F.mapHomologicalComplex (up ℤ) ⋙
        (DerivedCategory.Q : CochainComplex B ℤ ⥤ DerivedCategory B) ⟶
      (DerivedCategory.Q : CochainComplex A ℤ ⥤ DerivedCategory A) ⋙ functor F :=
  (Functor.Homotopy.cochainIso F).inv ≫
    Functor.whiskerLeft (HomotopyCategory.quotient A (up ℤ)) (unit F) ≫
    (Functor.associator
      (HomotopyCategory.quotient A (up ℤ))
      (DerivedCategory.Qh : HomotopyCategory A (up ℤ) ⥤ DerivedCategory A)
      (functor F)).hom ≫
    (Functor.isoWhiskerRight (DerivedCategory.quotientCompQhIso A) (functor F)).hom

/-- The natural transformation between total right-derived functors induced by a natural
transformation of additive functors. -/
@[stacks 05T2 "naturality of total right-derived functors"]
noncomputable def mapNatTrans {F G : A ⥤ B} [F.Additive] [G.Additive]
    [(Functor.Homotopy.toDerived F).HasRightDerivedFunctor
      (HomotopyCategory.quasiIso A (up ℤ))]
    [(Functor.Homotopy.toDerived G).HasRightDerivedFunctor
      (HomotopyCategory.quasiIso A (up ℤ))]
    (τ : F ⟶ G) : functor F ⟶ functor G :=
  Functor.RightDerived.mapNatTrans
    (F := Functor.Homotopy.toDerived F)
    (G := Functor.Homotopy.toDerived G)
    (DerivedCategory.Qh : HomotopyCategory A (up ℤ) ⥤ DerivedCategory A)
    (HomotopyCategory.quasiIso A (up ℤ))
    (Functor.whiskerRight (NatTrans.mapHomotopyCategory τ (up ℤ))
      (DerivedCategory.Qh : HomotopyCategory B (up ℤ) ⥤ DerivedCategory B))

-- The isomorphism laws in `mapNatIso` are Prop-valued fields; its forward and inverse maps are
-- the explicit canonical transformations supplied by total right-derived naturality.

end CategoryTheory.Functor.RightDerived.Homotopy
