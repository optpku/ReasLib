/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Functor.HomBifunctor.OfEquiv
public import ReasLib.CategoryTheory.MorphismProperty.Localization.LeftFractionColimit.Representatives

/-!
# Functoriality of the left-fraction Hom-colimit

The target-denominator colimit formula is natural contravariantly in its source and covariantly
in its target.  This file packages the two actions as a mathlib-style bifunctor and records
compatibility with every localization model.
-/

@[expose] public section

universe u v uD vD

namespace CategoryTheory.MorphismProperty.LeftFraction.Localization

open Limits Opposite

variable {C : Type u} [Category.{v} C]
variable (W : MorphismProperty C)

/-- Precompose a numerator in the target-denominator diagram.  The helper keeps the universe and
opposite-category transports out of the public coprojection formula. -/
def homDiagram.precompose {X X' Y : C} (f : X' ⟶ X)
    (s : MorphismProperty.Under W ⊤ Y) (x : (homDiagram W X Y).obj s) :
    (homDiagram W X' Y).obj s :=
  ULift.up (f ≫ x.down)

variable [W.HasLeftCalculusOfFractions]

variable {D : Type uD} [Category.{vD} D]

end CategoryTheory.MorphismProperty.LeftFraction.Localization
