/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Elements
public import Mathlib.CategoryTheory.FiberedCategory.BasedCategory
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Basic
public import ReasLib.CategoryTheory.Fibered.FiberIsoClassCopresheaf
public import ReasLib.CategoryTheory.Fibered.InGroupoids.Elements

/-!
# The canonical based morphism to fibrewise isomorphism classes

The canonical functor from a category cofibered in groupoids to the category of elements of its
covariant fibrewise isomorphism-class functor.
-/

@[expose] public section

open CategoryTheory
open scoped BasedFunctor

universe u v uF vF

namespace CategoryTheory.BasedFunctor

variable {C : Type u} [Category.{v} C]
variable {F : Type uF} [Category.{vF} F]

end CategoryTheory.BasedFunctor
