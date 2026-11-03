/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.Algebra.Homology.DerivedCategory.LocalCohomology.Completion.Stabilization

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace Ideal.LocalCohomology

/- Lemma 52.9.5: for a Noetherian local ring `A` with a proper ideal `I`, an `I`-adically complete
ring and a dualizing complex, a finite `A`-module `M`, the bound
`HasDimensionLE I d`, and the stated depth/dimension alternative away from
`V(I)` and the closed point, there is an ideal `J₀` with
`V(J₀) ∩ V(I) = {IsLocalRing.closedPoint A}` such that every admissible
`J ≤ J₀` has its derived `I`-adic completion map inducing an isomorphism on
homology in every degree `i ≤ s`. -/

end Ideal.LocalCohomology
