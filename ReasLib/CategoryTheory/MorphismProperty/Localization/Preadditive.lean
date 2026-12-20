/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Localization.CalculusOfFractions.Preadditive
public import Mathlib.CategoryTheory.Preadditive.Opposite
public import Mathlib.CategoryTheory.Preadditive.Transfer
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Preadditive Localizations

This file complements mathlib's left-fraction preadditive localization API with the dual
right-fraction construction.  The canonical localization also receives the additive and
finite-product instances needed to use it as an additive category.

The right-fraction instances have lower priority than mathlib's left-fraction instances.  Thus a
multiplicative system carrying both calculi uses the existing left-fraction owner, while a
right-only calculus still obtains the expected structure automatically.
-/

@[expose] public section

open CategoryTheory.Limits Opposite

universe w v u

namespace CategoryTheory

open MorphismProperty

namespace Localization

variable {C : Type u} [Category.{v} C] [Preadditive C]
variable {D : Type u} [Category.{w} D]

/-- The preadditive structure transported from the opposite of a right-fraction localization. -/
@[implicit_reducible]
noncomputable def preadditiveOfHasRightCalculusOfFractions
    (L : C ⥤ D) (W : MorphismProperty C) [L.IsLocalization W]
    [W.HasRightCalculusOfFractions] : Preadditive D :=
  @Preadditive.ofFullyFaithful D _ Dᵒᵖᵒᵖ _
    (@instPreadditiveOpposite Dᵒᵖ _ (preadditive L.op W.op)) (opOp D)
      (Functor.FullyFaithful.ofFullyFaithful (opOp D))

end Localization

namespace MorphismProperty.Localization

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- The canonical localization is preadditive when only a right calculus of fractions is
available.  Its low priority avoids a diamond with mathlib's left-fraction instance. -/
noncomputable instance (priority := 100) instPreadditiveOfHasRightCalculusOfFractions
    (W : MorphismProperty C) [W.HasRightCalculusOfFractions] : Preadditive W.Localization :=
  Localization.preadditiveOfHasRightCalculusOfFractions W.Q W

variable (W : MorphismProperty C) [W.HasLeftCalculusOfFractions]
  [W.HasRightCalculusOfFractions]

end MorphismProperty.Localization

end CategoryTheory
