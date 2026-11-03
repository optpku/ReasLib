/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor
public import Mathlib.CategoryTheory.Bicategory.LocallyDiscrete
public import Mathlib.CategoryTheory.Category.Cat
public import ReasLib.CategoryTheory.Cofibered.Fiber
public import ReasLib.CategoryTheory.Cofibered.InGroupoids

/-!
# Pseudofunctoriality of chosen pushforwards

Chosen pushforwards extend the standard groupoid fibres and their covariant fibre functors
to a pseudofunctor on the base category.
-/

@[expose] public section

universe u v uF vF

namespace CategoryTheory

open scoped Bicategory

variable {C : Type u} [Category.{v} C]
variable {F : Type uF} [Category.{vF} F]

end CategoryTheory
