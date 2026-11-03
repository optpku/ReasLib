/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Stack.Inertia.Groupoids.RelativeMaps
import Mathlib.Tactic.CrossRefAttribute

/-!
# Absolute inertia maps of groupoid stacks

The absolute forgetful map and identity section, their direct computations, and the criterion
characterizing when inertia forgetting is an equivalence.
-/

@[expose] public section

universe u v w vS

namespace CategoryTheory

open BasedCategory

variable {C : Type u} [Category.{v} C]
variable {J : GrothendieckTopology C}

namespace StackOver.Groupoids.inertia

end StackOver.Groupoids.inertia

namespace StackOver.Groupoids.relativeInertia

end StackOver.Groupoids.relativeInertia

end CategoryTheory
