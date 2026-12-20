/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalLeftDerived
import Mathlib.Tactic.CrossRefAttribute

/-!
# Exact functors as left-derived models

An exact functor acts directly on derived categories.  This file compares that canonical action
with an arbitrary left-derived model at the homotopy-category localization.  The comparison map
is concrete data; its invertibility remains a separate proposition, so unfinished proofs cannot
select inverse morphism data.
-/

@[expose] public section

open CategoryTheory
open ComplexShape

noncomputable section

universe uA vA wA uB vB wB

namespace CategoryTheory.ExactFunctor.LeftDerived

variable {A : Type uA} [Category.{vA} A] [Abelian A] [HasDerivedCategory.{wA} A]
variable {B : Type uB} [Category.{vB} B] [Abelian B] [HasDerivedCategory.{wB} B]

/-- The canonical map from the derived-category action of an exact functor to any specified
left-derived model of its homotopy-to-derived functor. -/
@[stacks 015F "exact functor left-derived comparison"]
noncomputable def comparison
    (F : A ⥤ₑ B) (LF : DerivedCategory A ⥤ DerivedCategory B)
    (ε : (DerivedCategory.Qh : HomotopyCategory A (up ℤ) ⥤ DerivedCategory A) ⋙ LF ⟶
      Functor.Homotopy.toDerived F.obj)
    (hLF : LF.IsLeftDerivedFunctor ε (HomotopyCategory.quasiIso A (up ℤ))) :
    F.mapDerivedCategory ⟶ LF :=
  @Functor.leftDerivedLift
    (HomotopyCategory A (up ℤ)) (DerivedCategory A) (DerivedCategory B)
    _ _ _ LF (Functor.Homotopy.toDerived F.obj)
    (DerivedCategory.Qh : HomotopyCategory A (up ℤ) ⥤ DerivedCategory A)
    ε (HomotopyCategory.quasiIso A (up ℤ)) inferInstance hLF
    F.mapDerivedCategory F.obj.mapDerivedCategoryFactorsh.hom

/-- Upgrade the exact-model comparison to an isomorphism from an explicit invertibility
certificate. -/
@[stacks 015F "exact functor left-derived comparison isomorphism"]
noncomputable def comparisonIso
    (F : A ⥤ₑ B) (LF : DerivedCategory A ⥤ DerivedCategory B)
    (ε : (DerivedCategory.Qh : HomotopyCategory A (up ℤ) ⥤ DerivedCategory A) ⋙ LF ⟶
      Functor.Homotopy.toDerived F.obj)
    (hLF : LF.IsLeftDerivedFunctor ε (HomotopyCategory.quasiIso A (up ℤ)))
    (h : IsIso (comparison F LF ε hLF)) : F.mapDerivedCategory ≅ LF :=
  @asIso _ _ _ _ (comparison F LF ε hLF) h

end CategoryTheory.ExactFunctor.LeftDerived
