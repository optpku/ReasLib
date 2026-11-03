/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.FullSubbicategory.Equivalence
public import ReasLib.CategoryTheory.Fibered.Inertia.Sets.RelativeFunctoriality
public import ReasLib.CategoryTheory.Fibered.Stack.InSetsOver.Iso
public import ReasLib.CategoryTheory.Fibered.Stack.Inertia.Sets.Comparisons
public import ReasLib.CategoryTheory.Fibered.Stack.Inertia.Setoids.RelativeMaps
import Mathlib.Tactic.CrossRefAttribute

/-!
# Relative inertia maps for stacks in sets

The concrete maps are lifted from the neutral setoid-stack construction. Computation rules
expose them directly at the setoid-stack and based-category levels. The separate owner equations
relate the resulting objects to the neutral set-fibred model when transport is required.
-/

@[expose] public section

universe u v w vS

namespace CategoryTheory

open BasedCategory
open scoped Bicategory

variable {C : Type u} [Category.{v} C]
variable {J : GrothendieckTopology C}

namespace StackOver.Sets

end StackOver.Sets

end CategoryTheory
