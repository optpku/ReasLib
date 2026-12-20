/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# The regular locus of a prime spectrum

This file owns the regular locus independently of the `J`-ring hierarchy.  The locus is concrete
data; openness conditions and `J`-ring predicates live in downstream files.
@stack 07P7
-/

universe u

namespace PrimeSpectrum

variable (R : Type u) [CommRing R]

/-- The regular locus of `Spec R` consists of primes whose local rings are regular. -/
@[stacks 07P7 "regular locus"]
def regularLocus : Set (PrimeSpectrum R) :=
  { p | IsRegularLocalRing (Localization.AtPrime p.asIdeal) }

/-- Textbook notation for the regular locus of an affine spectrum. -/
scoped[PrimeSpectrum] notation "Reg(Spec " R ")" => regularLocus R

end PrimeSpectrum

open PrimeSpectrum
open scoped PrimeSpectrum

