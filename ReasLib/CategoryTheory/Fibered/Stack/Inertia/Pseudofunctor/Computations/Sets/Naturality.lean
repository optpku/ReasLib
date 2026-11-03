/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Stack.Inertia.Pseudofunctor.Computations.Sets.Coherence

/-!
# Naturality computations for set-stack inertia

Named `1`- and `2`-cell naturality equations for inertia forgetting and the identity section.
-/

@[expose] public section

universe u v w vS

namespace CategoryTheory

open scoped Bicategory

variable {C : Type u} [Category.{v} C]
variable {J : GrothendieckTopology C}

namespace StackOver.Sets.inertia

end StackOver.Sets.inertia

namespace StackOver.Sets.Inertia.pseudofunctor.forget

end StackOver.Sets.Inertia.pseudofunctor.forget

namespace StackOver.Sets.Inertia.pseudofunctor.identitySection

end StackOver.Sets.Inertia.pseudofunctor.identitySection

end CategoryTheory
