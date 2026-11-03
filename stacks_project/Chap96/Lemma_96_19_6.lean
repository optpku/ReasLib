/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.AbelianSheaf.Exactness
import StacksCheckRecall

/-!
# Exactness of abelian sheaves after inverse image along a covering 1-morphism

The source-facing statement is provided by the shared exactness owner.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory FiberedCategoryOver.Groupoids
open scoped Bicategory

universe u w

/- Lemma 96.19.6: source-facing bridge to the exactness reflection theorem. -/

