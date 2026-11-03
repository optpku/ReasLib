/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Groupoids.Presheaf.BaseChange

/-!
# Inverse-image comparison for a two-fibre product

The canonical inverse-image square is available from the shared presheaf
base-change owner.
-/

open CategoryTheory
open FiberedCategoryOver.Groupoids (toFunctor)
open scoped Bicategory

universe u v uT vT w

