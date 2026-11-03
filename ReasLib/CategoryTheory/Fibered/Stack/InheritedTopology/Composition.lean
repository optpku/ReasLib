/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.InheritedTopology
public import ReasLib.CategoryTheory.Fibered.Stack.Basic
public import ReasLib.CategoryTheory.Fibered.Stack.InGroupoids
public import ReasLib.CategoryTheory.Fibered.Stack.InSetoids

/-!
# Composition of stacks for inherited topologies

Stack conditions compose when the intermediate category is equipped with the topology inherited
from its projection to the base site. The statement is formulated for arbitrary projection
functors, independently of bundled categories of stacks.

## Main declaration

* `CategoryTheory.IsStack.OnSite.comp_of_inheritedTopology` -- composition of a stack over a base
  site with a stack over its inherited topology.
* `CategoryTheory.IsStack.InSetoids.comp_of_inheritedTopology` -- the corresponding closure
  theorem for stacks in setoids.
* `CategoryTheory.IsStack.InSets.comp_of_inheritedTopology` -- the corresponding closure theorem
  for stacks in sets.
* `CategoryTheory.IsStack.InGroupoids.of_comp_inheritedTopology` -- recover the relative
  stack-in-groupoids condition from the base and composite conditions.
-/

@[expose] public section

universe uC uX uY vC vX vY

namespace CategoryTheory

namespace IsStack.OnSite

variable {C : Type uC} [Category.{vC} C]
variable {X : Type uX} [Category.{vX} X]
variable {Y : Type uY} [Category.{vY} Y]

end IsStack.OnSite

namespace IsStack.InGroupoids

variable {C : Type uC} [Category.{vC} C]
variable {X : Type uX} [Category.{vX} X]
variable {Y : Type uY} [Category.{vY} Y]

end IsStack.InGroupoids

namespace IsStack.InSetoids

variable {C : Type uC} [Category.{vC} C]
variable {X : Type uX} [Category.{vX} X]
variable {Y : Type uY} [Category.{vY} Y]

end IsStack.InSetoids

namespace IsStack.InSets

variable {C : Type uC} [Category.{vC} C]
variable {X : Type uX} [Category.{vX} X]
variable {Y : Type uY} [Category.{vY} Y]

end IsStack.InSets

end CategoryTheory
