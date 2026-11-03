/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Sites.Over
public import ReasLib.CategoryTheory.Fibered.InGroupoids
import Mathlib.Tactic.CrossRefAttribute

/-!
# Slice categories of categories fibred in groupoids

For a category fibred in groupoids, slicing at an object is equivalent to slicing the base at
its image.  This is a property of the projection functor itself, independently of a topology or
of the bundled `FiberedCategoryOver` bicategory.

## Main declarations

* `CategoryTheory.Functor.IsFibered.InGroupoids.overPost.isEquivalence` — the slice equivalence
  induced by a groupoid-fibred projection.
-/

@[expose] public section

universe uC uS vC vS

namespace CategoryTheory

namespace Functor.IsFibered.InGroupoids

variable {C : Type uC} {S : Type uS}
variable [Category.{vC} C] [Category.{vS} S]

end Functor.IsFibered.InGroupoids

end CategoryTheory
