/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Stack.Inertia.Pseudofunctor.Computations.Basic.Coherence

/-!
# Naturality computations for stack inertia

Naturality of the forgetful and identity-section transformations on `1`- and `2`-morphisms.
-/

@[expose] public section

universe u v w vS

namespace CategoryTheory

open scoped Bicategory

variable {C : Type u} [Category.{v} C]
variable {J : GrothendieckTopology C}

namespace StackOver.inertia

end StackOver.inertia

namespace StackOver.Inertia.pseudofunctor

namespace forget

end forget

namespace identitySection

end identitySection

end StackOver.Inertia.pseudofunctor

end CategoryTheory
