/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Inertia.Setoids.AbsoluteTransformations.Maps
public import ReasLib.CategoryTheory.Fibered.Inertia.Setoids.Closure
public import ReasLib.CategoryTheory.Fibered.Inertia.Setoids.RelativeFunctoriality.Stable
public import ReasLib.CategoryTheory.Fibered.Stack.InSetoidsOver
public import ReasLib.CategoryTheory.Fibered.Stack.Inertia.Groupoids.Objects
import Mathlib.Tactic.CrossRefAttribute

/-!
# Inertia objects of stacks in setoids

Bundled relative and absolute inertia objects in `StackOver.Setoids`, together with the
setoid-fibre closure facts used by their constructors.
-/

@[expose] public section

universe u v w vS

namespace CategoryTheory.StackOver.Setoids

variable {C : Type u} [Category.{v} C]
variable {J : GrothendieckTopology C}

end CategoryTheory.StackOver.Setoids
