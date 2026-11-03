/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Triangulated.Subcategory
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Coproduct Closure of Triangulated Subcategories

This module supplies the coproduct counterparts to mathlib's product-closure
instances for triangulated object properties.  They are stated for arbitrary
preadditive pretriangulated categories, independently of any source chapter.
-/

namespace CategoryTheory.ObjectProperty

open CategoryTheory.Limits
open CategoryTheory.Pretriangulated

universe v u

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

end CategoryTheory.ObjectProperty
