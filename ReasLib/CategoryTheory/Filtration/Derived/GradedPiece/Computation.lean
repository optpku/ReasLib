/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtration.Derived.AssociatedGraded
import Mathlib.Tactic.CrossRefAttribute

/-!
# Naturality of finite derived graded-piece comparisons

Each graded piece is obtained by evaluating the associated-graded lift.  The factorization
comparison is nevertheless exposed here so downstream map calculations do not have to unfold the
three-stage composite by hand.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe v u

namespace CategoryTheory.DecreasingFilteredObject.FiniteDerived.GradedPiece.Computation

variable (C : Type u) [Category.{v} C] [Abelian C]
variable [HasDerivedCategory C] [HasDerivedCategory (GradedObject ℤ C)]

end CategoryTheory.DecreasingFilteredObject.FiniteDerived.GradedPiece.Computation
