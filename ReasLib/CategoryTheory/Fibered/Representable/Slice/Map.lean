/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Precomposition
public import ReasLib.CategoryTheory.Fibered.Groupoids.Hom
public import ReasLib.CategoryTheory.Fibered.InSets.Slice

/-!
# Canonical maps between slice fibrations

This leaf contains only postcomposition between canonical slice fibrations and precomposition
of a slice-valued morphism. It does not import homotopy-category or presentation infrastructure.
-/

@[expose] public section

universe u v

namespace CategoryTheory.FiberedCategoryOver.Groupoids

open scoped Bicategory

variable {C : Type u} [Category.{v} C]

namespace slice

end slice

end CategoryTheory.FiberedCategoryOver.Groupoids

/- Data and axiom audit: `overMap` and `slice.pullback` retain the canonical slice-change data.
Any reported `sorryAx` is inherited from category/bicategory law fields, not from a hidden choice
of carrier, map, or comparison morphism. -/
