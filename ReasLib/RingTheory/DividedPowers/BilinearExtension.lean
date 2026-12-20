/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.Ring.MinimalAxioms
public import Mathlib.RingTheory.DividedPowers.DPMorphism

/-!
# Bilinear second-order extensions

For a commutative ring `A`, two `A`-modules `M` and `N`, and a bilinear map
`q : M → M → N`, this module defines operations on triples in `A × M × N`.
The product combines the scalar product and the scalar actions with the contribution
`q m m' + q m' m` in the third component.

The module also defines the divided powers with indices shifted down by one or two,
setting the value to zero when the shifted index would be negative.
-/

@[expose] public section

universe u v w

namespace DividedPowers

/-- The explicit triple carrier for a bilinear second-order extension. -/
def BilinearExtension (A : Type u) (M : Type v) (N : Type w)
    [CommRing A] [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    (q : M →ₗ[A] M →ₗ[A] N) := A × M × N

namespace BilinearExtension

variable {A : Type u} {M : Type v} {N : Type w}
variable [CommRing A] [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
variable (q : M →ₗ[A] M →ₗ[A] N)

/-- The canonical element of the extension represented by an explicit triple. -/
def ofTriple (x : A × M × N) : BilinearExtension A M N q := x

/-- The underlying triple of an element of the bilinear extension. -/
def toTriple (a : BilinearExtension A M N q) : A × M × N := a

/-- Addition on the explicit triple carrier. -/
instance instAdd : Add (BilinearExtension A M N q) where
  add a b := ofTriple q (toTriple q a + toTriple q b)

/-- Zero on the explicit triple carrier. -/
instance instZero : Zero (BilinearExtension A M N q) where
  zero := ofTriple q 0

/-- Negation on the explicit triple carrier. -/
instance instNeg : Neg (BilinearExtension A M N q) where
  neg a := ofTriple q (-toTriple q a)

/-- Scalar multiplication on the explicit triple carrier. -/
instance instSMul : SMul A (BilinearExtension A M N q) where
  smul a x := ofTriple q (a • toTriple q x)

/-- The displayed symmetrized multiplication on triples. -/
def mul (a b : BilinearExtension A M N q) : BilinearExtension A M N q :=
  ofTriple q (
    (toTriple q a).1 * (toTriple q b).1,
    (toTriple q a).1 • (toTriple q b).2.1 + (toTriple q b).1 • (toTriple q a).2.1,
    (toTriple q a).1 • (toTriple q b).2.2 + (toTriple q b).1 • (toTriple q a).2.2 +
      q (toTriple q a).2.1 (toTriple q b).2.1 + q (toTriple q b).2.1 (toTriple q a).2.1)

/-- The q-dependent multiplication on the extension. -/
instance instMul : Mul (BilinearExtension A M N q) where
  mul := mul q

/-- The unit for the explicit triple multiplication. -/
instance instOne : One (BilinearExtension A M N q) where
  one := ofTriple q (1, 0, 0)

/-- The predecessor divided power, with the negative index convention interpreted as zero. -/
def dpowPred {I : Ideal A} (gamma : DividedPowers I) (n : ℕ) (x : A) : A :=
  if n = 0 then 0 else gamma.dpow (n - 1) x

/-- The twice-predecessor divided power, with negative indices interpreted as zero. -/
def dpowPredTwo {I : Ideal A} (gamma : DividedPowers I) (n : ℕ) (x : A) : A :=
  if n < 2 then 0 else gamma.dpow (n - 2) x

end BilinearExtension
end DividedPowers
