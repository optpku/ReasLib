/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Pretriangulated.PostnikovSystem.Morphism.Category
public import ReasLib.CategoryTheory.DisplayedCategory.Transport

/-!
# Displayed category of Postnikov systems

This leaf presents finite Postnikov systems as displayed objects over their finite rows.  The
existing `PostnikovSystem.Morphism.changeBase` transport and its category-law API remain the
canonical owners of dependent equalities.
-/

@[expose] public section

open CategoryTheory.ComposableArrows
open CategoryTheory.Pretriangulated

universe v u

namespace CategoryTheory.PostnikovSystem.Morphism

variable {D : Type u} [Category.{v} D] [Limits.HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, Functor.Additive (shiftFunctor D n)] [Pretriangulated D]

end CategoryTheory.PostnikovSystem.Morphism

end
