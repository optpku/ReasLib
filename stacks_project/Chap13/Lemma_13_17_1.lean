/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.Closure
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.ObjectProperty
open scoped CategoryTheory DerivedCategory.CohomologyIn

universe w v u

/- Lemma 13.17.1 (`06UQ`) (1): the canonical full subcategory of `D(A)` consists of objects
whose cohomology lies degreewise in the chosen weak Serre subcategory. -/
@[stacks 06UQ "(1)"] #check DerivedCategory.cohomologyIn
@[stacks 06UQ "(1)"] #check DerivedCategory.CohomologyIn

/- Lemma 13.17.1 (`06UQ`) (2): the bounded-below, bounded-above, and bounded versions use the
same degreewise cohomology condition in their canonical derived categories. -/
@[stacks 06UQ "(2)"] #check DerivedCategory.Plus.CohomologyIn
@[stacks 06UQ "(2)"] #check DerivedCategory.Minus.CohomologyIn
@[stacks 06UQ "(2)"] #check DerivedCategory.Bounded.CohomologyIn
@[stacks 06UQ "(2)"] #check DerivedCategory.Plus.CohomologyIn.mem_iff
@[stacks 06UQ "(2)"] #check DerivedCategory.Minus.CohomologyIn.mem_iff
@[stacks 06UQ "(2)"] #check DerivedCategory.Bounded.CohomologyIn.mem_iff

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A]
variable (P : ObjectProperty A) [IsWeakSerreClass P]

/- Lemma 13.17.1 (`06UQ`) (1): the unbounded cohomology-in property is strictly full, stable
under retracts, and triangulated. -/

/- Lemma 13.17.1 (`06UQ`) (2): each bounded cohomology-in property inherits the same three
closure properties from the unbounded owner. -/

