/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.ObjectProperty.ContainsZero
public import ReasLib.CategoryTheory.Filtration.Finite
public import ReasLib.CategoryTheory.Filtration.ZeroMorphisms

/-!
# Zero Object in Filtered Objects

When the ambient category has a zero object, the category of filtered objects inherits one.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

universe v u

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasZeroObject C]

namespace DecreasingFilteredObject

/-- The filtered object whose ambient object is zero and every stage is maximal. -/
noncomputable abbrev zeroObject : DecreasingFilteredObject C where
  obj := (0 : C)
  filtration :=
    { toFun := fun _ ↦ ⊤
      monotone' := fun _ _ _ ↦ le_rfl }

end DecreasingFilteredObject

end CategoryTheory
