/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Stack.Inertia.Pseudofunctor.Computations.Sets.Action

/-!
# Coherence computations for set-stack inertia

Readouts for the strict and ordinary pseudofunctor fields, including identity and composition
comparison cells.
-/

@[expose] public section

universe u v w vS

namespace CategoryTheory

open scoped Bicategory

variable {C : Type u} [Category.{v} C]
variable {J : GrothendieckTopology C}

namespace StackOver.Sets.Inertia.strictPseudofunctor

end StackOver.Sets.Inertia.strictPseudofunctor

namespace StackOver.Sets.Inertia.pseudofunctor

end StackOver.Sets.Inertia.pseudofunctor

end CategoryTheory
