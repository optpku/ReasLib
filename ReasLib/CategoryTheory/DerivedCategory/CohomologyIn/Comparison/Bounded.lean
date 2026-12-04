/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.Comparison
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.Bounded

/-!
# Derived comparison and bounded cohomology

This module brings together the derived comparison for the inclusion of a weak Serre full
subcategory and the cohomology conditions on bounded derived categories. An object satisfies
such a condition when its cohomology in every degree belongs to the given class. The imported
full subcategories and their ambient inclusions cover the bounded-below, bounded-above, and
bounded cases.
-/

@[expose] public section

open CategoryTheory.ObjectProperty
open DerivedCategory.TStructure

noncomputable section

universe w v u

namespace CategoryTheory.DerivedCategory.Bounded.CohomologyIn.Comparison

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A]
variable (P : ObjectProperty A) [IsWeakSerreClass P]

namespace Ambient

namespace functor

end functor

end Ambient

namespace functor

end functor

end CategoryTheory.DerivedCategory.Bounded.CohomologyIn.Comparison
