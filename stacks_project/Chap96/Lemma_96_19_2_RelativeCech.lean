/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Groupoids.RelativeCech.Complex

/-! Compatibility check for the relative Čech complex. -/

open CategoryTheory Functor FiberedCategoryOver.Groupoids FiberedCategoryOver.Groupoids.Cech
open scoped Bicategory Simplicial

universe u v wA

variable {C : Type u} [Category.{v} C]
variable {U X : FiberedCategoryOver.Groupoids C}

