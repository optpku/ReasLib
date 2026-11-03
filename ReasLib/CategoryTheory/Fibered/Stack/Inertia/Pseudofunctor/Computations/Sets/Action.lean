/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Inertia.Sets.AbsolutePseudofunctor
public import ReasLib.CategoryTheory.Fibered.Stack.Inertia.Pseudofunctor.Computations.Setoids
public import ReasLib.CategoryTheory.Fibered.Stack.Inertia.Pseudofunctor.Sets

/-!
# Local action of set-stack inertia

The named `1`-cell, `2`-cell, and local-Hom actions of the strict pseudofunctor, together with
readouts to the setoid-stack and based-category layers.
-/

@[expose] public section

universe u v w vS

namespace CategoryTheory

open BasedCategory
open scoped Bicategory

variable {C : Type u} [Category.{v} C]
variable {J : GrothendieckTopology C}

namespace StackOver.Sets.inertia

end StackOver.Sets.inertia

end CategoryTheory
