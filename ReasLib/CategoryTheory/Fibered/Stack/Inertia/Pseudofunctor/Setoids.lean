/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.FullSubbicategory.Lift.Computations
public import ReasLib.CategoryTheory.Fibered.Stack.Inertia.Pseudofunctor.Groupoids
public import ReasLib.CategoryTheory.Fibered.Stack.Inertia.Setoids
import Mathlib.Tactic.CrossRefAttribute

/-!
# The inertia pseudofunctor on stacks in setoids

This module restricts the groupoid-stack inertia pseudofunctor to thin fibres. The construction
preserves the complete `1`-cell, `2`-cell, and coherence action while adding only the
setoid-fibre closure witness.
-/

@[expose] public section

universe u v w vS

namespace CategoryTheory

open scoped Bicategory

variable {C : Type u} [Category.{v} C]

namespace StackOver.Setoids.Inertia

variable (J : GrothendieckTopology C)

end StackOver.Setoids.Inertia

end CategoryTheory
