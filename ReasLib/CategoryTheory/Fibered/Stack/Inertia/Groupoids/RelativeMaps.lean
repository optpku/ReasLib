/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.InducedBicategory.Iso
public import ReasLib.CategoryTheory.Fibered.Stack.Inertia.Groupoids.Comparisons
import Mathlib.Tactic.CrossRefAttribute

/-!
# Relative inertia maps of groupoid stacks

Structure maps and square functoriality for relative inertia, with computations directly on the
underlying groupoid-fibred morphisms.
-/

@[expose] public section

universe u v w vS

namespace CategoryTheory

open scoped Bicategory

variable {C : Type u} [Category.{v} C]
variable {J : GrothendieckTopology C}

namespace StackOver.Groupoids.relativeInertia

end StackOver.Groupoids.relativeInertia

end CategoryTheory
