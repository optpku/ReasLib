/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.FiberIsoClassPresheaf.Slice
public import ReasLib.CategoryTheory.Fibered.Stack.InGroupoids.Criterion
public import ReasLib.CategoryTheory.Fibered.Stack.InGroupoidsOver
import Mathlib.Tactic.CrossRefAttribute

/-!
# A slice-presheaf criterion for stacks in groupoids

The source condition is indexed by fiber objects and expressed through the canonical
bicategorical base change `FiberedCategoryOver.Groupoids.baseChange`. Fibered Yoneda identifies it
with the representation-independent condition over all slice morphisms, without introducing a
second slice-product carrier.
-/

@[expose] public section

universe u v

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]
variable {J : GrothendieckTopology C}
variable {X T : FiberedCategoryOver.Groupoids C}

namespace FiberedCategoryOver.Groupoids.Hom

end FiberedCategoryOver.Groupoids.Hom

namespace IsStack.InGroupoids

end IsStack.InGroupoids

end CategoryTheory
