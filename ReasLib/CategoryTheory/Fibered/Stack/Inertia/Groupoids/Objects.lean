/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Inertia.Groupoids.AbsoluteTransformations.Maps
public import ReasLib.CategoryTheory.Fibered.Inertia.Groupoids.RelativeFunctoriality.Stable
public import ReasLib.CategoryTheory.Fibered.Stack.InGroupoidsOver
public import ReasLib.CategoryTheory.Fibered.Stack.Inertia.Basic.Objects
import Mathlib.Tactic.CrossRefAttribute

/-!
# Inertia objects of stacks in groupoids

Bundled relative and absolute inertia objects in `StackOver.Groupoids`, together with the
closure facts needed by their constructors.
-/

@[expose] public section

universe u v w vS

namespace CategoryTheory.StackOver.Groupoids

variable {C : Type u} [Category.{v} C]
variable {J : GrothendieckTopology C}

end CategoryTheory.StackOver.Groupoids
