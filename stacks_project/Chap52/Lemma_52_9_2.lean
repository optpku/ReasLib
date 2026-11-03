/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.Algebra.Homology.DerivedCategory.LocalCohomology.Stabilization

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace Ideal.LocalCohomology

/- Lemma 52.9.2: for a Noetherian local ring `A` with a dualizing complex, an
ideal `I`, and a finite module `M`, assume that primes outside `V(I)` whose
intersection with `V(I)` is the closed point have quotient dimension at most
`d`, while all other such primes satisfy the stated depth/dimension
alternative. Then there is an ideal `J₀` with
`V(J₀) ∩ V(I) = {IsLocalRing.closedPoint A}` such that every `J ≤ J₀` with
the same intersection induces a bijection on supported cohomology through
degree `s`, and the resulting modules are annihilated by a power of `J₀ * I`. -/

end Ideal.LocalCohomology
