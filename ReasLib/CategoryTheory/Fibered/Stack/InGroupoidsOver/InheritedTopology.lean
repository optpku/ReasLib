/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Fibered.Stack.InheritedTopology.Composition
public import ReasLib.CategoryTheory.Fibered.Stack.InGroupoidsOver

/-!
# Inherited-topology stacks in groupoids

This module specializes the projection-level inherited-topology criterion to morphisms of the
bundled bicategory `StackOver.Groupoids J`.
-/

@[expose] public section

universe uC uX vC vX

namespace CategoryTheory

namespace StackOver.Groupoids.Hom

variable {C : Type uC} [Category.{vC} C]
variable {J : GrothendieckTopology C}

end StackOver.Groupoids.Hom

end CategoryTheory
