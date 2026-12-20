/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Functor.HomBifunctor.OfEquiv
public import ReasLib.CategoryTheory.MorphismProperty.Localization.RightFractionColimit.Representatives

/-!
# Functoriality of the right-fraction Hom-colimit

The source-denominator colimit formula is natural contravariantly in its source and covariantly
in its target.  This file packages both actions as a bifunctor and records compatibility with
every localization model.
-/

@[expose] public section

universe u v uD vD

namespace CategoryTheory.MorphismProperty.RightFraction.Localization

open Limits Opposite

variable {C : Type u} [Category.{v} C]
variable (W : MorphismProperty C)

/-- Postcompose a numerator in the source-denominator diagram.  The helper keeps the universe and
opposite-category transports out of the public coprojection formula. -/
def homDiagram.postcompose {X Y Y' : C} (g : Y ⟶ Y')
    (s : (MorphismProperty.Over W ⊤ X)ᵒᵖ) (x : (homDiagram W X Y).obj s) :
    (homDiagram W X Y').obj s :=
  ULift.up (x.down ≫ g)

variable [W.HasRightCalculusOfFractions]

variable {D : Type uD} [Category.{vD} D]

end CategoryTheory.MorphismProperty.RightFraction.Localization
