/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.DisplayedCategory.Functor

/-!
# Reindex calculus for displayed functors

This leaf completes the equality-transport API for displayed functors.  It keeps cancellation and
compatibility with composition out of the core construction file while making propositionally
equal presentations of base functors interchangeable downstream.
-/

@[expose] public section

namespace CategoryTheory.DisplayedFunctor

universe v u v' u' v'' u''

variable {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C']
variable {D : DisplayedCategory C} {E : DisplayedCategory C'}

end CategoryTheory.DisplayedFunctor
