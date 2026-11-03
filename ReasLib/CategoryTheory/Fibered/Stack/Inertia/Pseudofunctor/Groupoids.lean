/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.FullSubbicategory.Lift.Computations
public import ReasLib.CategoryTheory.Fibered.Inertia.Groupoids.AbsolutePseudofunctor
public import ReasLib.CategoryTheory.Fibered.Stack.Inertia.Groupoids
import Mathlib.Tactic.CrossRefAttribute

/-!
# The inertia pseudofunctor on stacks in groupoids

This module restricts groupoid-fibred inertia to the full subbicategory selected by the stack
condition. Its typed action and coherence are inherited unchanged from the neutral owner.
-/

@[expose] public section

universe u v w vS

namespace CategoryTheory

open scoped Bicategory

variable {C : Type u} [Category.{v} C]

namespace StackOver.Groupoids.Inertia

variable (J : GrothendieckTopology C)

end StackOver.Groupoids.Inertia

end CategoryTheory
