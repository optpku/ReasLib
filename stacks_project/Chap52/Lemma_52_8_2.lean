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

/- Lemma 52.8.2: let `I` and `J` be ideals of a Noetherian ring `A`, let `M` be a
finite `A`-module, and let `s d : ℤ`. Assume `A` has a dualizing complex. Outside
`V(I)`, impose the stated quotient-dimension condition on primes in
`PrimeSpectrum.associatedSubset I J` and the stated depth alternative on primes
outside that subset. Then there is `J₀ ≤ J` with
`V(J₀) ∩ V(I) = V(J) ∩ V(I)` such that every further `J' ≤ J₀` with the same
intersection has the same supported cohomology through degree `s`, uniformly
annihilated by a power of `J₀ * I`.

The canonical support map runs from support in `V(J₀)` to support in `V(J')`;
its asserted bijectivity recovers the inverse direction displayed in the source. -/

end Ideal.LocalCohomology
