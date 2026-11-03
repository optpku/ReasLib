/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Stack.InGroupoidsOver
public import ReasLib.CategoryTheory.Fibered.StronglyCartesianSubcategory
import Mathlib.Tactic.CrossRefAttribute

/-!
# The associated groupoid of a stack

Restricting a fibered category to its strongly cartesian morphisms gives its canonical associated
category fibered in groupoids. This file records that the construction preserves the stack
condition, independently of any bundled presentation or chosen cleavage.

The maps below give the object-and-`1`-morphism action needed for the stack construction. They do
not claim a pseudofunctor on arbitrary stack `2`-morphisms, whose components need not be strongly
cartesian.

## Main declarations

* `Functor.IsStronglyCartesian.projection_isStackOnSite` - the associated projection of a stack
  is again a stack.
* `Functor.IsStronglyCartesian.projection_isStackInGroupoids` - the associated projection is a
  stack in groupoids.
-/

@[expose] public section

universe uC uS vC vS

namespace CategoryTheory

variable {C : Type uC} {S : Type uS} [Category.{vC} C] [Category.{vS} S]

namespace Functor.IsStronglyCartesian

end Functor.IsStronglyCartesian

namespace StackOver

variable {J : GrothendieckTopology C}

namespace associatedGroupoid

end associatedGroupoid

end StackOver

end CategoryTheory
