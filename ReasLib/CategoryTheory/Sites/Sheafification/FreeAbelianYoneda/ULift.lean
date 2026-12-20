/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.Functor.FreeAbelianYoneda.ULift
public import ReasLib.CategoryTheory.Sites.Sheafification.FreeAbelian
public import Mathlib.CategoryTheory.Sites.Adjunction

/-!
# Universe-raised free abelian Yoneda sheaves

This leaf sheafifies the universe-raised free abelian Yoneda presheaf. It is the large-value
counterpart of `FreeAbelianYoneda.Weak` and keeps the site hom universe independent from the
universe in which the abelian sheaves take values.
-/

@[expose] public section

open CategoryTheory Opposite

noncomputable section

universe w v u

namespace CategoryTheory.GrothendieckTopology.FreeAbelianYoneda.ULift

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
variable [HasWeakSheafify J AddCommGrpCat.{max w v}]

/-- The universe-raised free abelian Yoneda functor followed by sheafification. -/
noncomputable abbrev functor : C ⥤ Sheaf J AddCommGrpCat.{max w v} :=
  CategoryTheory.FreeAbelianYoneda.ULift.functor.{u, v, w} ⋙
    presheafToSheaf J AddCommGrpCat.{max w v}

/-- The sheafification of the universe-raised free abelian representable at `U`. -/
@[stacks 03AB "universe-raised free then sheafify"]
noncomputable abbrev obj (U : C) : Sheaf J AddCommGrpCat.{max w v} :=
  (functor.{w} J).obj U

/-- The sheafified universe-raised free abelian Yoneda morphism induced by `f`. -/
noncomputable abbrev map {U V : C} (f : U ⟶ V) : obj.{w} J U ⟶ obj J V :=
  (functor.{w} J).map f

/-- Morphisms from the sheafified universe-raised free abelian representable at `U` are
equivalent to sections over `U`. -/
@[stacks 03AB "universe-raised evaluation", stacks 05NY "universe-raised"]
noncomputable def homEquiv {J : GrothendieckTopology C}
    [HasWeakSheafify J AddCommGrpCat.{max w v}]
    (U : C) (F : Sheaf J AddCommGrpCat.{max w v}) :
    (obj.{w} J U ⟶ F) ≃ F.obj.obj (op U) :=
  ((sheafificationAdjunction J AddCommGrpCat.{max w v}).homEquiv _ F).trans
    (CategoryTheory.FreeAbelianYoneda.ULift.homEquiv U F.1)

end CategoryTheory.GrothendieckTopology.FreeAbelianYoneda.ULift
