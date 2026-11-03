/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Stack.Pullback.Pseudofunctor.Construction

import Mathlib.Tactic.CrossRefAttribute

/-!
# Ambient action computations for fixed-base pullback on stacks

This leaf identifies the action of the ambient-valued pullback pseudofunctor before the stack
condition is restored by a full-subbicategory lift.
-/

@[expose] public section

noncomputable section

universe uC uD uS vC vD vS

namespace CategoryTheory

variable {C : Type uC} {D : Type uD}
variable [Category.{vC} C] [Category.{vD} D]

namespace StackOver.Pullback

end StackOver.Pullback

end CategoryTheory
