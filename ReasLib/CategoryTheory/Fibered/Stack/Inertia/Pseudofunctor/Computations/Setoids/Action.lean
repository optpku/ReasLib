/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Inertia.Setoids.AbsolutePseudofunctor
public import ReasLib.CategoryTheory.Fibered.Stack.Inertia.Pseudofunctor.Computations.Groupoids
public import ReasLib.CategoryTheory.Fibered.Stack.Inertia.Pseudofunctor.Setoids
public import ReasLib.CategoryTheory.Fibered.Stack.InSetoidsOver.Forgetful

/-!
# The action of setoid-stack inertia

This file owns the local Hom action of setoid-stack inertia and its forgetful computations.
-/

@[expose] public section

universe u v w vS

namespace CategoryTheory

open BasedCategory
open scoped Bicategory

variable {C : Type u} [Category.{v} C]
variable {J : GrothendieckTopology C}

namespace StackOver.Setoids.inertia

end StackOver.Setoids.inertia

end CategoryTheory
