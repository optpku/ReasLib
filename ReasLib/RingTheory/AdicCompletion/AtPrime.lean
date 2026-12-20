/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Spectrum.Prime.RingHom
public import Mathlib.RingTheory.AdicCompletion.Completeness
public import Mathlib.RingTheory.LocalRing.Quotient
public import ReasLib.RingTheory.RingHom.Local.MaximalIdeal
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Completed local rings at prime ideals

This file provides the completed local ring attached to a bundled prime and
the functorial map induced by a ring map and a prime lying above
it.  The global notation `R̂[p]` names the completed local ring and is shared
by the regularity and approximation APIs.
-/

open IsLocalRing

universe u v

namespace PrimeSpectrum

/-- The completion of the local ring `R_p` at its maximal ideal. -/
@[stacks 0CAR "completed local ring at a prime"]
abbrev CompletedLocalRing {R : Type u} [CommRing R] (p : PrimeSpectrum R) : Type u :=
  AdicCompletion (maximalIdeal (Localization.AtPrime p.asIdeal))
    (Localization.AtPrime p.asIdeal)

notation:max "R̂[" p "]" => PrimeSpectrum.CompletedLocalRing p

end PrimeSpectrum

namespace RingHom

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]

end RingHom

namespace AdicCompletion

variable {R : Type u} [CommRing R]

end AdicCompletion
