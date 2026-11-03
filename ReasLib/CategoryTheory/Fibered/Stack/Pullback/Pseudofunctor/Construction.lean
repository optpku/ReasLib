/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.FullSubbicategory.Pseudofunctor
public import ReasLib.CategoryTheory.Fibered.CategoricalPullback.Stack
public import ReasLib.CategoryTheory.Fibered.Pullback.Pseudofunctor
public import ReasLib.CategoryTheory.Fibered.Stack.Over
import Mathlib.Tactic.CrossRefAttribute

/-!
# Construction of fixed-base pullback on stacks

The neutral fibred-category pullback pseudofunctor is precomposed with the forgetful
pseudofunctor from stacks and then lifted through the full subbicategory selected by the source
stack condition. This file owns the construction; its action and comparison computations are in
focused sibling leaves.
-/

@[expose] public section

noncomputable section

universe uC uD uS vC vD vS

namespace CategoryTheory

open Bicategory Limits ObjectProperty
open scoped Bicategory

variable {C : Type uC} {D : Type uD}
variable [Category.{vC} C] [Category.{vD} D]

namespace StackOver.Pullback

end StackOver.Pullback

namespace StackOver

end StackOver

end CategoryTheory
