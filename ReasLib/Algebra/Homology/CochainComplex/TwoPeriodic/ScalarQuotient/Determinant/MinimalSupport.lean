/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.TwoPeriodic.ScalarQuotient.Determinant.Invariance
public import ReasLib.Algebra.Homology.CochainComplex.TwoPeriodic.ScalarQuotient.Determinant.ShortExact
public import ReasLib.RingTheory.Ideal.AssociatedPrime.Filtration
public import ReasLib.RingTheory.Module.Support.Minimal

/-!
# Scalar-quotient determinants and minimal support

This module reexports determinant theory for scalar quotients of two-periodic
endomorphism complexes alongside results on associated primes and module support.
It also exposes prime filtrations, whose successive factors are quotients by
prime ideals, and the multiplicity of a prime among those factors.
-/

@[expose] public section

open scoped BigOperators

universe u v

namespace CategoryTheory.TwoPeriodicEndomorphism

end CategoryTheory.TwoPeriodicEndomorphism
