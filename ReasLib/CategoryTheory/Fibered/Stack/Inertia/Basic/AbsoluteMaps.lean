/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Inertia.Cartesian.Stable.Maps
public import ReasLib.CategoryTheory.Fibered.Stack.Inertia.Basic.RelativeMaps
import Mathlib.Tactic.CrossRefAttribute

/-!
# Absolute inertia maps of stacks

The absolute forgetful map and identity section, together with the comparison equations linking
them to relative inertia.
-/

@[expose] public section

universe u v w vS

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]
variable {J : GrothendieckTopology C}

namespace StackOver.inertia

end StackOver.inertia

namespace StackOver.relativeInertia

end StackOver.relativeInertia

end CategoryTheory
