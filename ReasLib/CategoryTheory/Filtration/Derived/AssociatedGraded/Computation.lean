/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtration.Derived.AssociatedGraded
import Mathlib.Tactic.CrossRefAttribute

/-!
# Naturality of the finite associated-graded derived comparison

The associated-graded localization lift is defined in `Derived.AssociatedGraded`.  This leaf owns
the forward and inverse naturality equations used when calculating its action on maps.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe v u

namespace CategoryTheory.DecreasingFilteredObject.FiniteDerived.AssociatedGraded.Computation

variable (C : Type u) [Category.{v} C] [Abelian C]
variable [HasDerivedCategory (GradedObject ℤ C)]

end CategoryTheory.DecreasingFilteredObject.FiniteDerived.AssociatedGraded.Computation
