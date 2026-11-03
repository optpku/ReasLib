/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.CategoryCohomology.Computation
import StacksCheckRecall

@[expose] public section

/-!
# Example 21.42.1: computing category cohomology

The composable-arrow complex is owned by `CategoryCohomology.Bar`.  It is functorial and exact in
the coefficient presheaf, defines a universal cohomological delta functor, and computes
`Sheaf.functorH` after specializing to the chaotic topology.
-/

open CategoryTheory

/- Example 21.42.1 (Computing cohomology) (08RZ): the cohomology functors on the chaotic site are
computed functorially by the composable-arrow bar complex. -/

end
