/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Shift.ShiftedHom.AddCommGrp
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Functorial shifted Hom groups

This leaf packages the additive shifted Hom construction in its two categorical variables.  The
source variable is presented on the opposite category, so the resulting bifunctor has ordinary
covariant map direction in both slots.  The definitions are independent of derived categories;
derived `Ext` APIs should use these owners instead of rebuilding the same functors locally.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe v u

namespace CategoryTheory.ShiftedHom.AddCommGrp

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive]

end CategoryTheory.ShiftedHom.AddCommGrp

end
