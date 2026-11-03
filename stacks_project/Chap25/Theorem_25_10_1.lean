/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.Hypercovering.Cech.ColimitComparison
import StacksCheckRecall

/-!
# Cohomology and hypercoverings

The homotopy refinement category, its Cech cohomology diagram, the actual pointwise colimit
functor, and the comparison with objectwise sheaf cohomology are owned by
`ReasLib.CategoryTheory.Sites.Hypercovering.Cech`.
-/

open CategoryTheory

/- Theorem 25.10.1: for every object `X` of a site with pullbacks and every `i : ℕ`, there is
a refinement-natural comparison from hypercovering Cech cohomology to `H^i(X, -)` whose
induced map on the refinement colimit is an isomorphism. -/

