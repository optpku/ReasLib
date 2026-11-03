/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.InducedBicategory.Iso
public import ReasLib.CategoryTheory.Fibered.Inertia.Cartesian.Stable.Relative.Maps
public import ReasLib.CategoryTheory.Fibered.Stack.Inertia.Basic.Comparisons
import Mathlib.Tactic.CrossRefAttribute

/-!
# Relative inertia maps of stacks

The forgetful map, identity section, relative-to-absolute comparison, and square-induced map,
with direct computations on their ambient fibered-category morphisms.
-/

@[expose] public section

universe u v w vS

namespace CategoryTheory

open scoped Bicategory

variable {C : Type u} [Category.{v} C]
variable {J : GrothendieckTopology C}

namespace StackOver.relativeInertia

end StackOver.relativeInertia

end CategoryTheory
