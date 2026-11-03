/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Sites.Sheaf
public import ReasLib.CategoryTheory.Fibered.FiberIsoClassPresheaf.Basic
public import ReasLib.CategoryTheory.Fibered.Setoids.AssociatedSets.Basic
public import ReasLib.CategoryTheory.Fibered.Stack.InSetoids
import Mathlib.Tactic.CrossRefAttribute

/-!
# The stack criterion for fibrewise isomorphism classes

This leaf owns the projection-level criterion only.  The associated stack and its comparison
maps live in the sibling `AssociatedSets` leaves, so importing the criterion does not pull in the
full bundled construction.
-/

@[expose] public section

universe uC uS vC vS

namespace CategoryTheory

variable {C : Type uC} {S : Type uS} [Category.{vC} C] [Category.{vS} S]

namespace IsStack.InSetoids

end IsStack.InSetoids

end CategoryTheory
