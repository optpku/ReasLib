/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.Algebra.Homology.DerivedCategory.LocalCohomology.Stabilization.Finiteness

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace Ideal.LocalCohomology

/- Lemma 52.9.3: under the hypotheses of Lemma 52.9.2, if every prime
`p ∈ V(I)` other than the closed point satisfies
`moduleDepth (Localization.AtPrime p.asIdeal)
  (LocalizedModule.AtPrime p.asIdeal M) + ringKrullDim (A ⧸ p.asIdeal) > s`,
then there is one ideal `J₀` with `V(J₀) ∩ V(I)` equal to the closed point
such that for every `J' ≤ J₀` with the same intersection, the supported
cohomology comparison is bijective through degree `s` and these modules are
annihilated by a power of `J₀ * I`. The supported cohomology of this same `J₀`
is finite over `A` through degree `s`. -/

end Ideal.LocalCohomology
