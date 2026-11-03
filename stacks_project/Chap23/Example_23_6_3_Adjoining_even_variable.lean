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
# Adjoining an even variable

The reusable algebra, divided-monomial convolution, parity reindexing, canonical divided powers,
base inclusion, and mapping property are owned by `NonnegGradedAlgebra.Adjoin.Even`.  Its universal
property records all divided monomials, not merely the first generator.  Explicit coefficient
formulas are exposed through `Adjoin.Even.IsCanonical`, while `Adjoin.Even.dpAlgebra` is the bundled
object used downstream.

The snapshot `a04446e57ec1` of Tag 09PI omits `Nat.uniformBell n i` for higher divided
monomials and in its distribution formula.  The formulas below include it, following the
composition axiom in Tag 09PG (7) and the factorial calculation in Tag 07H5.
-/

universe u v

namespace NonnegGradedAlgebra

variable {R : Type u} [CommRing R]

section Source

variable (A : NonnegGradedAlgebra.{u, v} R) (d : ℕ)

/- Example 23.6.3 (Adjoining even variable) (1): adjoining a variable in positive even degree to a
divided-power graded algebra produces the bundled divided-power algebra `A⟨T⟩`. -/

/- Example 23.6.3 (Adjoining even variable) (2): divided monomials multiply with the canonical
coefficient `Nat.choose (i + j) i`. -/

/- Example 23.6.3 (Adjoining even variable) (3): the divided power of a positive-tail coefficient
family is the sum over finitely supported exponent distributions of total weight `n`. -/

/- Example 23.6.3 (Adjoining even variable) (4): in canonical coefficient coordinates the full
divided-power operation is the antidiagonal convolution of `gammaA` with the positive-tail
formula. -/

/- Example 23.6.3 (Adjoining even variable) (5): the base inclusion is a morphism of
divided-power graded algebras. -/

/- Example 23.6.3 (Adjoining even variable) (6): the canonical divided powers send `T^(i)` to
`Nat.uniformBell n i • T^(n*i)` in coefficient coordinates. -/

/- Example 23.6.3 (Adjoining even variable) (7): the explicit formulas and base restriction
determine a unique divided-power structure on the bundled extension. -/

end Source

#check @Adjoin.ShiftSum
#check @Adjoin.Even.Piece

#check @Adjoin.Even.generator
#check @Adjoin.Even.dividedMonomial
#check @Adjoin.Even.DividedMonomials

#check @Adjoin.Even.Coeffs
#check @Adjoin.Even.PositiveCoeffs
#check @Adjoin.Even.PositiveCoeffs.constant
#check @Adjoin.Even.PositiveCoeffs.tail
#check @Adjoin.Even.monomial
#check @Adjoin.Even.one
#check @Adjoin.Even.ofPositive
#check @Adjoin.Even.tPower
#check @Adjoin.Even.PositiveCoeffs.toCoeffs
#check @Adjoin.Even.PositiveCoeffs.toCoeffs_add
#check @Adjoin.Even.PositiveCoeffs.toCoeffs_smul

end NonnegGradedAlgebra
