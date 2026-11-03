/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Stack.Inertia.Groupoids.AbsoluteMaps
public import ReasLib.CategoryTheory.Bicategory.FullSubbicategory.Equivalence
public import ReasLib.CategoryTheory.Fibered.Stack.Inertia.Setoids.RelativeMaps
import Mathlib.Tactic.CrossRefAttribute

/-!
# Absolute inertia maps of setoid stacks

The absolute forgetful map and identity section, their groupoid-stack and setoid-fibred
computations, and the resulting objectwise equivalence.
-/

@[expose] public section

universe u v w vS

namespace CategoryTheory

open scoped Bicategory

variable {C : Type u} [Category.{v} C]
variable {J : GrothendieckTopology C}

namespace StackOver.Setoids.inertia

end StackOver.Setoids.inertia

namespace StackOver.Setoids.relativeInertia

end StackOver.Setoids.relativeInertia

end CategoryTheory
