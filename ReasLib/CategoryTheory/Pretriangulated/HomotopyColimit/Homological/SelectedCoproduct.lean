/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Pretriangulated.HomotopyColimit.Homological.Exactness
public import Mathlib.CategoryTheory.Triangulated.Yoneda
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Selected-Coproduct Telescope Triangles

@stack 094A

This file specializes the presentation-level image comparison to a telescope
triangle built from the coproduct selected by a `HasCoproduct` instance.  It
does not introduce a second comparison morphism: every statement refers
directly to `Presentation.imageComparison`.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite

universe v₁ u₁ v₂ u₂

noncomputable section

namespace CategoryTheory.HomotopyColimit.SelectedCoproduct

variable {D : Type u₁} [Category.{v₁} D] [HasZeroObject D] [Preadditive D]
  [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
variable {A : Type u₂} [Category.{v₂} A]
variable {K : ℕ ⥤ D} [HasCoproduct K.obj] {X : D}

namespace PreadditiveCoyoneda

namespace ImageComparison

end ImageComparison

end PreadditiveCoyoneda

end CategoryTheory.HomotopyColimit.SelectedCoproduct

end
