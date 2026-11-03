/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Pretriangulated.Subcategory.Coproduct
public import Mathlib.CategoryTheory.Triangulated.Orthogonal
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Orthogonal Extension Products

This leaf records the two canonical semiorthogonal extension products of a
triangulated object property.  The statements belong to `ObjectProperty`, not
to a particular localization or semiorthogonal-decomposition construction.
-/

namespace CategoryTheory.ObjectProperty

universe v u

variable {D : Type u} [Category.{v} D] [Limits.HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (CategoryTheory.shiftFunctor D n).Additive] [Pretriangulated D]

end CategoryTheory.ObjectProperty
