/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.Comparison
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.Bounded
public import ReasLib.CategoryTheory.ObjectProperty.Cover
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Bounded-Above Derived Comparison

This file restricts the weak-Serre derived comparison to bounded-above
objects. Under the epi-lift condition, the comparison is an equivalence.
-/

open CategoryTheory.ObjectProperty
open DerivedCategory.TStructure

noncomputable section

universe w v u

namespace CategoryTheory.DerivedCategory.Minus.CohomologyIn.Comparison

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A]
variable (P : ObjectProperty A)

section Basic

variable [IsWeakSerreClass P]

namespace Ambient

namespace functor

end functor

end Ambient

namespace functor

end functor

end Basic

section Equivalence

variable [P.IsSerreClass]

variable [P.HasEpiLift]

end Equivalence

end CategoryTheory.DerivedCategory.Minus.CohomologyIn.Comparison
