/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Stack.Inertia.Pseudofunctor.Computations.Basic.Action

/-!
# Strict coherence computations for stack inertia

Computations for the object, local action, identity comparison, and composition comparison of the
strict stack inertia pseudofunctor.
-/

@[expose] public section

universe u v w vS

namespace CategoryTheory

open scoped Bicategory

variable {C : Type u} [Category.{v} C]
variable {J : GrothendieckTopology C}

namespace StackOver.Inertia.strictPseudofunctor

end StackOver.Inertia.strictPseudofunctor

end CategoryTheory
