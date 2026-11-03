/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.Dualizing.Normalized.RegularQuotient
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open CategoryTheory.Pretriangulated

noncomputable section

universe u

/- Lemma 47.16.10: if `f` is a regular element in the maximal ideal of a Noetherian local
ring `A`, then derived coextension to `A ⨸ principalIdeal f` is normalized dualizing and,
after restriction to `D(A)`, is the first object of the distinguished triangle whose second map
is multiplication by `f` on the original normalized dualizing complex. -/

