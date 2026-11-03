/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Sites.Grothendieck
public import ReasLib.CategoryTheory.Fibered.CategoryOver.Cleavage
public import ReasLib.CategoryTheory.Fibered.CategoryOver.Fiber
public import ReasLib.CategoryTheory.Fibered.Cleavage.LocalEquality

/-!
# Local-equality quotients of fibred categories

`Functor.Cleavage.LocalEquality` owns the cleavage-explicit relation and its
canonical mathlib quotient category.  This module only fixes the standard
chosen cleavage of a bundled `FiberedCategoryOver`, then packages the quotient
functor as a morphism of fibred categories.
-/

@[expose] public section

universe u v w vS

namespace CategoryTheory

open scoped CategoryTheory.Bicategory

variable {C : Type u} [Category.{v} C]

namespace FiberedCategoryOver

namespace LocalEquality

namespace QuotientTotal

end QuotientTotal

end LocalEquality

end FiberedCategoryOver

end CategoryTheory
