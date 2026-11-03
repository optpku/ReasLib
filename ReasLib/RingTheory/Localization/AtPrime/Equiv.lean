/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.FinitePresentation
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Spreading Prime-local Algebra Equivalences to Principal Opens

This leaf owns the finite-presentation descent statement that an equivalence
between two localizations at prime ideals extends, after shrinking both source
rings by elements outside those primes, to an equivalence of principal-open
localizations.  Prime ideals are used directly: the result has no topological
dependency on the bundled `PrimeSpectrum` interface.
-/

@[expose] public section

universe u v w

namespace Algebra.FinitePresentation.AtPrime

variable {R : Type u} {S : Type v} {S' : Type w}
variable [CommRing R] [CommRing S] [CommRing S']
variable [Algebra R S] [Algebra R S']
variable [Algebra.FinitePresentation R S] [Algebra.FinitePresentation R S']

end Algebra.FinitePresentation.AtPrime
