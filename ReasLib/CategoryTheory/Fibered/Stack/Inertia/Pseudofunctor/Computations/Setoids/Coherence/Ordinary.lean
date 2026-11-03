/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Stack.Inertia.Pseudofunctor.Computations.Setoids.Action

/-!
# Ordinary coherence computations for setoid-stack inertia

This file records the fields and comparison cells of the ordinary inertia pseudofunctor.
-/

@[expose] public section

universe u v w vS

namespace CategoryTheory

open BasedCategory
open scoped Bicategory

variable {C : Type u} [Category.{v} C]
variable {J : GrothendieckTopology C}

namespace StackOver.Setoids.Inertia.pseudofunctor

end StackOver.Setoids.Inertia.pseudofunctor

end CategoryTheory
