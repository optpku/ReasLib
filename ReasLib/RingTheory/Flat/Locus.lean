/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.RingTheory.FinitePresentation
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.Flat.Localization.AtPrime

/-!
# Flatness Loci of Modules

The set of target primes where a module is flat over a fixed base ring, together with pointwise
and finite-presentation criteria.
-/

@[expose] public section

universe u v w

namespace Module

section Basic

variable (R : Type u) (S : Type v) (M : Type w)
variable [CommSemiring R] [CommSemiring S] [Algebra R S]
variable [AddCommMonoid M] [Module S M] [Module R M] [IsScalarTower R S M]

/-- The locus in `Spec(S)` where the localization of `M` is flat over the fixed base ring `R`. -/
@[stacks 00RC "flatness locus over a base ring"]
def flatOverBaseLocus : Set (PrimeSpectrum S) :=
  { q | Module.Flat R (LocalizedModule.AtPrime q.asIdeal M) }

end Basic

section FinitePresentation

variable (R : Type u) (S : Type v) (M : Type w)
variable [CommRing R] [CommRing S] [Algebra R S]
variable [AddCommGroup M] [Module S M] [Module R M] [IsScalarTower R S M]
variable [Algebra.FinitePresentation R S] [Module.FinitePresentation S M]

end FinitePresentation

end Module
