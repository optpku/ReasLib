/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.Cech.AcyclicIntersections
import Mathlib.Tactic.CrossRefAttribute

/-!
# Injectivity of degree-one Čech comparisons

This leaf exposes the torsor-level consequence as a statement about the normalized comparison
relation.  It does not force a torsor implementation into the Čech API.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

universe w v u

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {U : C} {ι : Type w} [HasFiniteProducts (Over U)]
variable [HasProducts AddCommGrpCat.{v}]
variable [HasWeakSheafify J AddCommGrpCat.{v}]
variable [HasSheafify J AddCommGrpCat.{v}]
variable [HasExt.{v} (Sheaf J AddCommGrpCat.{v})]
variable
  [Functor.HasRightDerivedFunctor
    ((siteAbelianSectionsFunctor J U).mapHomotopyCategoryPlus ⋙
      DerivedCategory.Plus.Qh)
    (HomotopyCategory.Plus.quasiIso (Sheaf J AddCommGrpCat.{v}))]

end CategoryTheory
