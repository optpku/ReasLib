/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.PseudoPullback.Projections
public import ReasLib.CategoryTheory.Fibered.BasedCategory.NaturalIso
public import ReasLib.CategoryTheory.Fibered.Fiber.Isomorphism

/-! # Componentwise lifts into based pseudo-pullbacks

A supplied square of based functors determines its literal lift. The common base,
the two object and arrow images, and the comparison isomorphism are retained.
No universal-property existence certificate is used to select a functor.
-/

@[expose] public section

open CategoryTheory
open scoped BasedFunctor Bicategory

noncomputable section

universe u v uA vA uX vX uY vY uS vS

namespace CategoryTheory.BasedCategory.PseudoPullback

variable {C : Type u} [Category.{v} C]
variable {A : BasedCategory.{vA, uA} C}
variable {X : BasedCategory.{vX, uX} C} {Y : BasedCategory.{vY, uY} C}
variable {S : BasedCategory.{vS, uS} C}
variable (F : X ⥤ᵇ S) (G : Y ⥤ᵇ S)
variable (left : A ⥤ᵇ X) (right : A ⥤ᵇ Y) (e : left ⋙ F ≅ right ⋙ G)

end CategoryTheory.BasedCategory.PseudoPullback
