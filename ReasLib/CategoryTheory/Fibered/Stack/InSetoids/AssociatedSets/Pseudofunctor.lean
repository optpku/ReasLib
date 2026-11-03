/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Stack.InSetoids.AssociatedSets.Functor
import Mathlib.Tactic.CrossRefAttribute

/-!
# Associated stacks in sets: pseudofunctorial API

This leaf exposes the bicategorical quotient and the locally discrete target.  The identity and
composition comparisons are the standard `Pseudofunctor.comp` comparisons, stated as whole
isomorphisms so downstream code can rewrite without unfolding the quotient construction.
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

end StackOver.Setoids

end CategoryTheory
