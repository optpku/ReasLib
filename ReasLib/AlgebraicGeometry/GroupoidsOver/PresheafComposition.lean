/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Limits.Types.Limits
public import ReasLib.CategoryTheory.Fibered.Groupoids.Hom.OneCell
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Basic
public import ReasLib.CategoryTheory.Functor.RightKanExtension.Composition

/-!
# Functoriality of presheaf pullback and pushforward along 1-morphisms

For composable 1-morphisms of categories fibred in groupoids over `(Sch/S)_fppf`,
presheaf pullback is strictly functorial and presheaf pushforward is functorial
up to the canonical right Kan extension comparison isomorphism.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Functor FiberedCategoryOver.Groupoids
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry

variable {S : Scheme.{u}} {X Y Z : GroupoidsOver S} (f : X ⟶ Y) (g : Y ⟶ Z)

/-- The canonical isomorphism from presheaf pushforward along a composite of
morphisms of groupoid fibrations to the composite of their pushforward functors. -/
def presheafPushforwardCompIso :
    ((toFunctor (f ≫ g)).op.ran :
      (X.totalᵒᵖ ⥤ Type (u + 1)) ⥤ (Z.totalᵒᵖ ⥤ Type (u + 1))) ≅
      ((toFunctor f).op.ran ⋙ (toFunctor g).op.ran :
        (X.totalᵒᵖ ⥤ Type (u + 1)) ⥤ (Z.totalᵒᵖ ⥤ Type (u + 1))) :=
  ranCompIso (toFunctor f).op (toFunctor g).op

end AlgebraicGeometry

end
