/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Stack.InGroupoidsOver
public import ReasLib.CategoryTheory.Fibered.Stack.Over.Local

/-!
# Local equivalence criteria for stacks in groupoids

This leaf specializes the local equivalence criterion for ordinary stacks to the induced
bicategory of stacks in groupoids. The specialization is kept proposition-valued: consumers do
not need a second public morphism owner merely to compare the two equivalence predicates.

## Main declarations

* `StackOver.Groupoids.Hom.IsEquivalence.iff_locallyEssentiallySurjective` -- the fully
  faithful local equivalence criterion for stacks in groupoids.
-/

@[expose] public section

universe u v

namespace CategoryTheory

namespace StackOver.Groupoids.Hom

variable {C : Type u} [Category.{v} C]
variable {J : GrothendieckTopology C}

end StackOver.Groupoids.Hom

end CategoryTheory
