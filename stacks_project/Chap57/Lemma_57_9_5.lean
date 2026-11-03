/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.TruncationSplit
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped DerivedCategory.CohomologyIn

universe u

/- Lemma 57.9.5: if a bounded coherent complex on a regular Noetherian scheme has a cohomology
gap of the dimension, then it splits as the biproduct of its lower and upper truncations. -/

