/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.MorphismProperty.Localization.FiniteFractions
import StacksCheckRecall

@[expose] public section

open CategoryTheory.MorphismProperty

universe u v uI uD vD

namespace CategoryTheory.Localization

variable {C : Type u} {D : Type uD} [Category.{v} C] [Category.{vD} D]
variable (L : C ⥤ D) (W : MorphismProperty C)
variable [L.IsLocalization W] [W.HasRightCalculusOfFractions]
variable {I : Type uI} [Finite I] {X : C} {Y : I → C}
variable (g : ∀ i, L.obj X ⟶ L.obj (Y i))

/- Lemma 4.27.13: a finite family of morphisms in a localization with common source admits
right-fraction representatives with one common denominator. -/

end CategoryTheory.Localization
