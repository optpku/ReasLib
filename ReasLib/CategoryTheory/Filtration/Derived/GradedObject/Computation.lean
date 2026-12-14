/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtration.Derived.GradedObject
import Mathlib.Tactic.CrossRefAttribute

/-!
# Evaluation of finite derived graded objects

This leaf exposes the components of the canonical comparison between evaluation of the
graded-object-valued derived functor and the direct derived graded-piece functor.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe v u

namespace CategoryTheory.DecreasingFilteredObject.FiniteDerived.Graded.Computation

variable (C : Type u) [Category.{v} C] [Abelian C]
variable [HasDerivedCategory C] [HasDerivedCategory (GradedObject ℤ C)]

end CategoryTheory.DecreasingFilteredObject.FiniteDerived.Graded.Computation
