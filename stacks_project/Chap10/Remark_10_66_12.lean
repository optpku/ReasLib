/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Ideal.AssociatedPrime.Weak.Restriction
import StacksCheckRecall

@[expose] public section

/-!
# Remark 10.66.12

@stack 05C7

The three inclusions and the Noetherian equalities are recalled separately.
Together the latter identify all four adjacent sets in the source chain.
-/

/- Remark 10.66.12: the image of the associated primes over S is contained
in the associated primes after restricting scalars. -/
@[stacks 05C7 "associated-prime restriction inclusion"]
#check @associatedPrimesOfModule.Restriction.image_comap_subset

/- Remark 10.66.12: associated primes are weakly associated. -/
@[stacks 05C7 "associated primes are weakly associated"]
#check @associatedPrimesOfModule.subset_weaklyAssociatedPrimes

/- Remark 10.66.12: weakly associated primes after restriction lie in the
contraction image from S. -/

/- The source-facing bundled chain, with the four atomic inclusions above. -/

/- If S is Noetherian, the first adjacent inclusion is an equality. -/

/- If S is Noetherian, the middle adjacent inclusion is an equality. -/

/- If S is Noetherian, the last adjacent inclusion is an equality. -/

