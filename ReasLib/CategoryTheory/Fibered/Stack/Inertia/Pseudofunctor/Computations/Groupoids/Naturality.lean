/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Stack.Inertia.Pseudofunctor.Computations.Groupoids.Coherence

/-!
# Naturality computations for groupoid-stack inertia

This file records naturality of forgetting and of the identity section, including their
ordinary-pseudofunctor `2`-cell equations.
-/

@[expose] public section

universe u v w vS

namespace CategoryTheory

open BasedCategory
open scoped Bicategory

variable {C : Type u} [Category.{v} C]
variable {J : GrothendieckTopology C}

namespace StackOver.Groupoids.inertia

end StackOver.Groupoids.inertia

namespace StackOver.Groupoids.Inertia.pseudofunctor

namespace forget

end forget

namespace identitySection

end identitySection

end StackOver.Groupoids.Inertia.pseudofunctor

end CategoryTheory
