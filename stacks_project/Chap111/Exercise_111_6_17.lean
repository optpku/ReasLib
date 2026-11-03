/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Field.Rat
public import Mathlib.Data.PNat.Basic
public import Mathlib.RingTheory.HopkinsLevitzki
public import ReasLib.RingTheory.Spectrum.Prime.Artinian
public import ReasLib.RingTheory.MvPolynomial.SquareZero.Noetherian
import StacksCheckRecall

@[expose] public section

open TopologicalSpace

universe u

/- Exercise 111.6.17: Noetherian rings have Noetherian spectra, but the converse is false.
The rational polynomial ring in positive-natural-number variables modulo the ideal generated
by the individual variable squares has Noetherian spectrum and is not a Noetherian ring. -/

section

variable {R : Type u} [CommSemiring R] [IsNoetherianRing R]

/- Companion: a Noetherian commutative semiring has Noetherian prime spectrum. -/
#check (PrimeSpectrum.instNoetherianSpace R : NoetherianSpace (PrimeSpectrum R))

end

/- Companion: the counterexample has Noetherian spectrum. -/

section

variable {R : Type u} [CommSemiring R] [IsArtinianRing R]

/- Companion: an Artinian commutative semiring has Artinian prime spectrum. -/

end

/- Companion: the same counterexample has Artinian spectrum. -/

section

variable {R : Type u} [CommRing R] [IsArtinianRing R]

/- Companion: an Artinian ring has finite prime spectrum. -/
#check (inferInstance : Finite (PrimeSpectrum R))

/- Companion: an Artinian ring has discrete prime spectrum. -/
#check (inferInstance : DiscreteTopology (PrimeSpectrum R))

/- Companion: Hopkins–Levitzki, so a non-Noetherian ring is not Artinian. -/
#check (inferInstance : IsNoetherianRing R)

end

section

variable {X : Type u} [TopologicalSpace X] [Finite X]

/- Companion: finite spaces are Artinian. -/

end

/- Companion: the square-zero quotient is local over a local coefficient ring. -/

/- Companion: over a field the maximal ideal of the square-zero quotient is locally nilpotent. -/

/- Companion: with infinitely many variables, a nonzero class remains nonzero after multiplying
by a fresh generator. -/

