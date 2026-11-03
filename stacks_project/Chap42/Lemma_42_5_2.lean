/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.LocalRing.TameSymbol.TotalFractionRing
import StacksCheckRecall

@[expose] public section

open scoped nonZeroDivisors

universe u v w

section

variable (A : Type u) (K : Type v) [CommRing A] [IsLocalRing A]
  [IsNoetherianRing A] [CommRing K] [Algebra A K] [IsFractionRing A K]

/- Lemma 42.5.2 (1): the integral tame symbol extends canonically to a
bimultiplicative map on the units of the fraction field. -/

/- Lemma 42.5.2 (2): on integral nonzerodivisors, the extended map agrees
with every factorization formula defining the tame symbol. -/

/- Lemma 42.5.2 (3): the integral tame symbol is multiplicative in its first
argument. -/

/- Lemma 42.5.2 (4): the integral tame symbol is multiplicative in its second
argument. -/

/- Lemma 42.5.2 (5): on the diagonal, the integral tame symbol is the parity
sign of the principal quotient length. -/

/- Lemma 42.5.2 (6): with a unit in its first argument, the integral tame
symbol is the corresponding residue raised to the order of the second argument. -/

/- Lemma 42.5.2 (7): nonzerodivisors `a`, `b`, and `c = b - a` satisfy the
subtraction cross-product identity. -/

/- Lemma 42.5.2 (8): the extended tame symbol is multiplicative in its first
argument. -/

/- Lemma 42.5.2 (9): the extended tame symbol is multiplicative in its second
argument. -/

/- Lemma 42.5.2 (10): exchanging the arguments of the extended tame symbol
gives inverse values. -/

/- Lemma 42.5.2 (11): the extended tame symbol satisfies the Steinberg
relation. -/

end
