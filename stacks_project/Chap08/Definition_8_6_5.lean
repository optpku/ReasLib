/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Stack.InSetoidsOver
import StacksCheckRecall

@[expose] public section

/-!
# Definition 8.6.5 -- Stacks in setoids

The canonical owner is `CategoryTheory.StackOver.Setoids`.  It is the full sub-bicategory of
stacks in groupoids selected by the fiberwise setoid condition; its object and hom views live in
the same ReasLib module so later constructions need not rebuild induced-bicategory coercions.
-/

namespace CategoryTheory

/- Definition 8.6.5: stacks in setoids over `(C, J)` form the full induced 2-category of
`StackOver.Groupoids J` selected by `Functor.IsFibered.InSetoids` on the projection. -/

end CategoryTheory
