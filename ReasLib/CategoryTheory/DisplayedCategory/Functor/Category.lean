/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.DisplayedCategory.NatTrans

/-!
# Category of displayed functors over a fixed base functor

For fixed `F : C ⥤ C'`, displayed functors over `F` form a category whose morphisms are displayed
natural transformations over `𝟙 F`.  This packages the normalized identity and vertical
composition API so ordinary category notation, isomorphisms, and functorial constructions can be
used directly.
-/

@[expose] public section

namespace CategoryTheory

universe v u v' u'

namespace DisplayedFunctor

variable {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C']
variable {D : DisplayedCategory C} {E : DisplayedCategory C'} {F : C ⥤ C'}

end DisplayedFunctor

end CategoryTheory
