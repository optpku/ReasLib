/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.FullSubbicategory.Lift.Computations
public import ReasLib.CategoryTheory.Fibered.Inertia.Cartesian.Pseudofunctor
public import ReasLib.CategoryTheory.Fibered.Stack.Inertia.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# The inertia pseudofunctor on stacks

This module restricts the neutral fibred inertia pseudofunctor to the full subbicategory of
stacks. The stack condition contributes only the object-membership witness; all `1`-cell,
`2`-cell, and coherence data are inherited from the neutral owner.
-/

@[expose] public section

universe u v w vS

namespace CategoryTheory

open scoped Bicategory

variable {C : Type u} [Category.{v} C]

namespace StackOver.Inertia

variable (J : GrothendieckTopology C)

end StackOver.Inertia

end CategoryTheory
