/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.DisplayedCategory.Functor

/-!
# Computation for displayed functors

These small component lemmas keep identity and composite displayed functors usable without
unfolding their dependent structure.  The canonical data remain owned by `DisplayedFunctor.id`
and `DisplayedFunctor.comp`.
-/

@[expose] public section

namespace CategoryTheory

universe v u v' u' v'' u''

namespace DisplayedFunctor

variable {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C']
variable {C'' : Type u''} [Category.{v''} C'']
variable {D : DisplayedCategory C} {E : DisplayedCategory C'}
variable {E' : DisplayedCategory C''} {F : C ⥤ C'} {G : C' ⥤ C''}

end DisplayedFunctor

end CategoryTheory
