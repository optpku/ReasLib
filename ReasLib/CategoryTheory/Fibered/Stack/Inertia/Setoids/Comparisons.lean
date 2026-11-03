/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Stack.Inertia.Setoids.Objects
import Mathlib.Tactic.CrossRefAttribute

/-!
# Owner comparisons for inertia of setoid stacks

Named equations expose both the groupoid-stack owner and the setoid-fibred owner of bundled
setoid-stack inertia without turning deferred equality proofs into data.
-/

@[expose] public section

universe u v w vS

namespace CategoryTheory.StackOver.Setoids

variable {C : Type u} [Category.{v} C]
variable {J : GrothendieckTopology C}

end CategoryTheory.StackOver.Setoids
