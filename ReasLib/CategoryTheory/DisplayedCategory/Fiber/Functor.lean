/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.DisplayedCategory.Fiber
public import ReasLib.CategoryTheory.DisplayedCategory.Functor

/-!
# Displayed functors on intrinsic fibers

A displayed functor over `F : C ⥤ C'` restricts at every base object `X` to a functor from the
intrinsic fiber over `X` to the intrinsic fiber over `F.obj X`.  Equality transport along
`F.map_id X` is confined to the morphism computation theorem.
-/

@[expose] public section

namespace CategoryTheory

universe v u v' u' v'' u''

namespace DisplayedFunctor

variable {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C']
variable {D : DisplayedCategory C} {E : DisplayedCategory C'} {F : C ⥤ C'}

namespace Fiber

end Fiber

namespace fiberFunctor

end fiberFunctor

end DisplayedFunctor

end CategoryTheory
