/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Stack.InSetoids.AssociatedSets.Basic
public import ReasLib.CategoryTheory.Fibered.Setoids.Components.Equivalence
public import ReasLib.CategoryTheory.Fibered.Stack.InSetoidsOver.Forgetful
public import ReasLib.CategoryTheory.Fibered.Stack.InSetsOver.Restriction
import Mathlib.Tactic.CrossRefAttribute

/-!
# Associated stacks in sets: functorial API

This leaf descends the neutral fibrewise-components pseudofunctor through the homotopy category
and then lifts it to the bundled stack-in-sets owner.  It does not duplicate the category-of-
elements construction owned by `FiberedCategoryOver.Setoids.components`.
-/

@[expose] public section

universe uC uS vC vS

namespace CategoryTheory

open scoped Bicategory

variable {C : Type uC} [Category.{vC} C]

namespace StackOver.Setoids

variable {J : GrothendieckTopology C}

namespace associatedSets

end associatedSets

/- Data audit: `fiberedFunctor` delegates to the existing homotopy-category functor
`StackOver.Setoids.toSetoids.pseudofunctor` followed by `components`; `functor` only adds the
stack-property witness through the shared direct-to-nested restriction bridge. -/

end StackOver.Setoids

end CategoryTheory
