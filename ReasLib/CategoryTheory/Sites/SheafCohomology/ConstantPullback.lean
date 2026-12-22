/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Sites.Pullback
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.CategoryTheory.Sites.GlobalSections
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import Mathlib.CategoryTheory.Sites.ConstantSheaf
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic

/-!
# Inverse images of constant abelian sheaves

For a continuous functor of sites that sends a chosen terminal object to a terminal object,
`CategoryTheory.Functor.constantSheafPullbackIso` identifies the inverse image of the
constant sheaf associated to an abelian group with the constant sheaf associated to the
same group on the target site. The comparison uses uniqueness of left adjoints: the
composite of the constant sheaf and inverse image functors is left adjoint to evaluation
at the image terminal object, as is the constant sheaf functor on the target site.
-/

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
