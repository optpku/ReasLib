/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.Functor.FreeAbelianYoneda
public import ReasLib.CategoryTheory.Sites.Sheafification.FreeAbelian
public import Mathlib.CategoryTheory.Sites.Adjunction

/-!
# Weak-sheafification free abelian Yoneda API

This leaf owns the Hom/evaluation form of the free abelian Yoneda sheaf
construction. It only requires a weak sheafification adjunction. Additive and
canonical-sections refinements require `HasSheafify` and live in the parent
`FreeAbelianYoneda` leaf.
-/

@[expose] public section

open CategoryTheory Opposite

noncomputable section

universe u v

namespace CategoryTheory.GrothendieckTopology.FreeAbelianYoneda

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
variable [HasWeakSheafify J AddCommGrpCat.{v}]

/-- The functor obtained by freely abelianizing Yoneda presheaves and then sheafifying. -/
noncomputable abbrev functor : C ⥤ Sheaf J AddCommGrpCat.{v} :=
  yoneda ⋙ J.freeAbelianSheafFunctor

/-- The weak sheafification of the free abelian Yoneda presheaf represented by `U`. -/
@[stacks 03AB "free then sheafify"]
noncomputable abbrev obj (U : C) :
    Sheaf J AddCommGrpCat.{v} :=
  (functor J).obj U

/-- The sheafified free abelian Yoneda morphism induced by `f`. -/
noncomputable abbrev map {U V : C} (f : U ⟶ V) : obj J U ⟶ obj J V :=
  (functor J).map f

/-- Morphisms from the weakly sheafified free abelian representable at `U` to `F` are equivalent
to raw sections of `F` over `U`. -/
@[stacks 03AB "free-then-sheafify evaluation", stacks 05NY]
noncomputable def homEquiv
    (U : C) (F : Sheaf J AddCommGrpCat.{v}) :
    (obj J U ⟶ F) ≃ F.obj.obj (op U) :=
  ((sheafificationAdjunction J AddCommGrpCat.{v}).homEquiv _ F).trans
    (CategoryTheory.FreeAbelianYoneda.homEquiv U F.1)

end CategoryTheory.GrothendieckTopology.FreeAbelianYoneda
