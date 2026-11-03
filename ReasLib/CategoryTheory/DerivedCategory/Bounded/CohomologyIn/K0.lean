/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.DerivedCategory.Bounded.K0
public import ReasLib.CategoryTheory.DerivedCategory.Bounded.CohomologyIn
public import ReasLib.CategoryTheory.Pretriangulated.K0.Euler
public import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Grothendieck Groups of Bounded Cohomology-In Subcategories

For a weak Serre object property `P`, the degree-zero embedding and the
cohomological Euler characteristic identify `AbelianK0 P.FullSubcategory`
with the triangulated Grothendieck group of
`DerivedCategory.Bounded.CohomologyIn P`.
-/

open CategoryTheory.Limits
open CategoryTheory.ObjectProperty
open CategoryTheory.Pretriangulated
open scoped BigOperators

noncomputable section

universe w v u

namespace CategoryTheory.DerivedCategory.Bounded.CohomologyIn.K0

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A]
variable (P : ObjectProperty A) [IsWeakSerreClass P]

namespace Euler

end Euler

end CategoryTheory.DerivedCategory.Bounded.CohomologyIn.K0
