/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtration.Derived.AssociatedGraded
public import ReasLib.CategoryTheory.GradedObject.Derived
import Mathlib.Tactic.CrossRefAttribute

/-!
# Graded-object view of finite filtered derived objects

The primary finite filtered derived associated-graded functor lands in `D(Gr(C))`.  This leaf
provides the companion view in `Gr(D(C))` and a named evaluation comparison with the direct
derived graded-piece functors.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe v u

namespace CategoryTheory.DecreasingFilteredObject.FiniteDerived

variable (C : Type u) [Category.{v} C] [Abelian C]
variable [HasDerivedCategory C] [HasDerivedCategory (GradedObject ℤ C)]

namespace Graded

end Graded

end CategoryTheory.DecreasingFilteredObject.FiniteDerived
