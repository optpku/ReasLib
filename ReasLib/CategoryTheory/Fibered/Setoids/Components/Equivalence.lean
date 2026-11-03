/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Bicategory.Biequivalence
public import ReasLib.CategoryTheory.Fibered.Setoids.Components.Grothendieck

/-!
# Equivalence properties of fibrewise components

This file isolates the equivalence, essential-surjectivity, and Hom-space consequences of the
fibrewise-components constructions from their underlying data and computation API.
-/

@[expose] public section

universe u v vS

namespace CategoryTheory

open scoped Bicategory

variable {C : Type u} [Category.{v} C]

namespace FiberedCategoryOver.Setoids

end FiberedCategoryOver.Setoids

end CategoryTheory
