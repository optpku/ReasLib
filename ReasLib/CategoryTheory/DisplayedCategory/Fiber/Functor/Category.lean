/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.DisplayedCategory.Fiber.Functor
public import ReasLib.CategoryTheory.DisplayedCategory.Fiber.NatTrans
public import ReasLib.CategoryTheory.DisplayedCategory.Functor.Category

/-!
# Evaluation of displayed functors on a fixed intrinsic fiber

For a fixed base functor and base object, displayed functors and identity-base displayed natural
transformations evaluate to an ordinary functor category.  This is the canonical entry point for
fiberwise naturality arguments.
-/

@[expose] public section

namespace CategoryTheory

universe v u v' u'

namespace DisplayedFunctor.Fiber

variable {C : Type u} [Category.{v} C]
variable {C' : Type u'} [Category.{v'} C']
variable {D : DisplayedCategory C} {E : DisplayedCategory C'} {F : C ⥤ C'}

end DisplayedFunctor.Fiber

end CategoryTheory
