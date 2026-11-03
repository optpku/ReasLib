/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Stack.Inertia.Pseudofunctor.Basic

/-!
# Action of the inertia pseudofunctor on stacks

The strict pseudofunctor is the data owner. This leaf exposes its action through the public
`inertia.map`, `inertia.map₂`, and local Hom-functor interfaces.
-/

@[expose] public section

universe u v w vS

namespace CategoryTheory

open scoped Bicategory

variable {C : Type u} [Category.{v} C]
variable {J : GrothendieckTopology C}

namespace StackOver.inertia

end StackOver.inertia

end CategoryTheory
