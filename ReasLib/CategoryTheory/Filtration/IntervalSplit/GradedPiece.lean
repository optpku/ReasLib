/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtration.Exhaustive
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Preadditive.Injective.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
public import Mathlib.Data.Int.Interval

/-!
# Imports for graded pieces of decreasing filtrations

This module re-exports indexed filtrations with exhaustiveness, separatedness, and finiteness,
as well as basic results on abelian categories, injective objects in preadditive categories,
biproducts, and integer intervals. In an abelian category, the graded piece at an integer index
of a decreasing filtration is the quotient of the stage at that index by the next stage.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe v u

namespace CategoryTheory.DecreasingFiltration

end CategoryTheory.DecreasingFiltration
