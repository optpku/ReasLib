/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Stack.Inertia.Groupoids.Objects
import Mathlib.Tactic.CrossRefAttribute

/-!
# Owner comparisons for inertia of groupoid stacks

Named equations compare bundled groupoid-stack inertia with the neutral groupoid-fibred owners
used by the lower layer, without turning deferred equality proofs into data.
-/

@[expose] public section

universe u v w vS

namespace CategoryTheory.StackOver.Groupoids

variable {C : Type u} [Category.{v} C]
variable {J : GrothendieckTopology C}

end CategoryTheory.StackOver.Groupoids
