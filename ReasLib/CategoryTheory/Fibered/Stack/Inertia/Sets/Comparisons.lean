/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Stack.Inertia.Sets.Objects
import Mathlib.Tactic.CrossRefAttribute

/-!
# Owner comparisons for inertia of stacks in sets

These named equations compare the bundled stack-in-sets objects with their neutral setoid-stack
and set-fibred inertia models without turning deferred equality proofs into data.
-/

@[expose] public section

universe u v w vS

namespace CategoryTheory.StackOver.Sets

open scoped Bicategory

variable {C : Type u} [Category.{v} C]
variable {J : GrothendieckTopology C}

end CategoryTheory.StackOver.Sets
