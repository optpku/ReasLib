/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.AbelianSheaf.Additive
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import Mathlib.CategoryTheory.Sites.ConstantSheaf
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

noncomputable section

universe u v w r

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C] {D : Type u} [Category.{v} D]
    (F : C ⥤ D) (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    [F.IsContinuous J K]
    [HasSheafify J AddCommGrpCat.{max u v w}]
    [HasSheafify K AddCommGrpCat.{max u v w}]

/-- Inverse image identifies a constant abelian sheaf with the constant sheaf
of the same group when the site functor transports a terminal object. -/
def constantSheafPullbackIso {terminal : C} (h_terminal : IsTerminal terminal)
    (h_image : IsTerminal (F.obj terminal)) (A : AddCommGrpCat.{max u v w}) :
    (F.sheafPushforwardContinuous AddCommGrpCat.{max u v w} J K).leftAdjoint.obj
      ((constantSheaf J AddCommGrpCat.{max u v w}).obj A) ≅
      (constantSheaf K AddCommGrpCat.{max u v w}).obj A :=
  (((constantSheafAdj J AddCommGrpCat.{max u v w} h_terminal).comp
    (F.sheafAdjunctionContinuous AddCommGrpCat.{max u v w} J K)).leftAdjointUniq
      (constantSheafAdj K AddCommGrpCat.{max u v w} h_image)).app A

variable [RepresentablyFlat F]
    [HasExt.{r} (Sheaf J AddCommGrpCat.{max u v w})]
    [HasExt.{r} (Sheaf K AddCommGrpCat.{max u v w})]

end CategoryTheory.Functor
