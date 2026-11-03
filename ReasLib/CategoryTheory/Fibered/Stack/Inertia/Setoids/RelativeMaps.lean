/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.FullSubbicategory.Equivalence
public import ReasLib.CategoryTheory.Bicategory.InducedBicategory.Iso
public import ReasLib.CategoryTheory.Fibered.Stack.Inertia.Groupoids.RelativeMaps
public import ReasLib.CategoryTheory.Fibered.Stack.Inertia.Setoids.Comparisons
import Mathlib.Tactic.CrossRefAttribute

/-!
# Relative inertia maps of setoid stacks

Structure maps, square functoriality, and the relative-inertia equivalence, with normalized
readouts at both the groupoid-stack and setoid-fibred levels.
-/

@[expose] public section

universe u v w vS

namespace CategoryTheory

open scoped Bicategory

variable {C : Type u} [Category.{v} C]
variable {J : GrothendieckTopology C}

namespace StackOver.Setoids.relativeInertia

end StackOver.Setoids.relativeInertia

end CategoryTheory
