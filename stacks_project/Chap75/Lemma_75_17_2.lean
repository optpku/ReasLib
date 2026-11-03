/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Perfect.CohomologyDetection
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace CategoryTheory CategoryTheory.Limits
open scoped DerivedExt

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.DerivedQCoh

/- Lemma 75.17.2 (1): for a perfect object on a quasi-compact quasi-separated algebraic space,
there is a finite cohomological window whose vanishing detects vanishing of morphisms from
that object to any object of `D_QCoh(𝒪_X)`. -/

/- Lemma 75.17.2 (2): derived Ext from a perfect object to a bounded object of
`D_QCoh(𝒪_X)` vanishes outside a finite interval of integer degrees. -/

end AlgebraicGeometry.AlgebraicSpace.DerivedQCoh
