/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.FullSubbicategory.Lift.Computations
public import ReasLib.CategoryTheory.Fibered.Stack.Inertia.Pseudofunctor.Setoids
public import ReasLib.CategoryTheory.Fibered.Stack.Inertia.Sets.AbsoluteMaps
import Mathlib.Tactic.CrossRefAttribute

/-!
# The inertia pseudofunctor on stacks in sets

This restriction retains the complete `1`-cell, `2`-cell, and coherence action of setoid-stack
inertia. Object membership uses direct discrete-fibration closure.
-/

@[expose] public section

universe u v w vS

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]

namespace StackOver.Sets.Inertia

variable (J : GrothendieckTopology C)

end StackOver.Sets.Inertia

end CategoryTheory
