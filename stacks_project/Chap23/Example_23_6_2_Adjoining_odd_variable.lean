/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.DividedPowers.GradedAlgebra.AdjoinVariable.DividedPowers
import StacksCheckRecall

@[expose] public section

/-!
# Adjoining an odd variable

The reusable algebra, parity reindexing, canonical divided powers, base inclusion, and mapping
property are owned by `NonnegGradedAlgebra.Adjoin.Odd`.  The coefficient recursion is exposed by
`Adjoin.Odd.IsCanonical`, while `Adjoin.Odd.dpAlgebra` is the bundled object used downstream.  This
source facade records the positive odd-degree specialization from Example 23.6.2.
-/

universe u v

namespace NonnegGradedAlgebra

variable {R : Type u} [CommRing R]

section Source

variable (A : NonnegGradedAlgebra.{u, v} R) (d : ℕ)

/- Example 23.6.2 (Adjoining odd variable) (1): adjoining a variable in positive odd degree to a
divided-power graded algebra produces the bundled divided-power algebra `A⟨T⟩`. -/

/- Example 23.6.2 (Adjoining odd variable) (2): the canonical structure satisfies
`gamma 0 (x + yT) = 1` and
`gamma (n + 1) (x + yT) = gammaA (n + 1) x + gammaA n x * yT` in coefficient coordinates. -/

/- Example 23.6.2 (Adjoining odd variable) (3): the base inclusion is a morphism of
divided-power graded algebras. -/

/- Example 23.6.2 (Adjoining odd variable) (4): the explicit coefficient recursion and base
restriction uniquely determine the divided-power structure on the bundled extension. -/

end Source

#check @Adjoin.ShiftSum
#check @Adjoin.Odd.Piece

#check @Adjoin.Odd.generator
#check @Adjoin.Odd.generator_sq

#check @Adjoin.Odd.Coeffs
#check @Adjoin.Odd.PositiveCoeffs
#check @Adjoin.Odd.ofEven
#check @Adjoin.Odd.ofPositive

end NonnegGradedAlgebra
