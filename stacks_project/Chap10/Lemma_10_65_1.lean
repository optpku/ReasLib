/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Ideal.Quotient.Noetherian
public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.RingTheory.TensorProduct.DirectLimitFG
public import ReasLib.RingTheory.RingHom.Fiber.Quotient
public import ReasLib.RingTheory.Ideal.AssociatedPrime.Localization
public import ReasLib.RingTheory.Ideal.AssociatedPrime.Quotient
public import ReasLib.RingTheory.Ideal.AssociatedPrime.Filtration
public import ReasLib.RingTheory.Ideal.AssociatedPrime.Relative
public import ReasLib.Algebra.Module.Torsion.Basic
public import Mathlib.Tactic.CrossRefAttribute
public import Mathlib.RingTheory.Flat.Stability
public import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Relative assassins and finite witnesses

@stack 05GB

This file records the six sets compared in Lemma 10.65.1 and exposes the
source comparison as atomic statements. The reusable relative-assassin owner
is `relativeAssassin` from
`ReasLib.RingTheory.Ideal.AssociatedPrime.Relative`.
-/

@[expose] public section

open scoped TensorProduct Algebra.TensorProduct.Right

universe u v w x

section Definitions

variable {R : Type u} [CommRing R]
variable {S : Type v} [CommRing S] [Algebra R S]
variable {N : Type w} [AddCommGroup N] [Module S N]

/-- The quotient module `N / pN` used in the finite descriptions of the relative assassin. -/
abbrev relativeAssassinPrimeQuotient
    (R : Type u) [CommRing R] (S : Type v) [CommRing S] [Algebra R S]
    (N : Type w) [AddCommGroup N] [Module S N] (p : Ideal R) : Type w :=
  N ⧸ (Ideal.map (algebraMap R S) p) • (⊤ : Submodule S N)

/-- The fiber-spectrum image `A'` associated to `N` over `R → S`. -/
abbrev relativeAssassinAprime
    (R : Type u) [CommRing R] (S : Type v) [CommRing S] [Algebra R S]
    (N : Type w) [AddCommGroup N] [Module S N] : Set (PrimeSpectrum S) :=
  ⋃ p : PrimeSpectrum R,
    PrimeSpectrum.comap (algebraMap S (p.asIdeal.Fiber S)) ''
      {q : PrimeSpectrum (p.asIdeal.Fiber S) |
        q.asIdeal ∈ associatedPrimesOfModule (p.asIdeal.Fiber S)
          ((p.asIdeal.Fiber S) ⊗[S] N)}

/-- The finite quotient description `A_fin` of the relative assassin. -/
abbrev relativeAssassinAfin
    (R : Type u) [CommRing R] (S : Type v) [CommRing S] [Algebra R S]
    (N : Type w) [AddCommGroup N] [Module S N] : Set (PrimeSpectrum S) :=
  {q : PrimeSpectrum S |
    q.asIdeal ∈ associatedPrimesOfModule S
      (relativeAssassinPrimeQuotient R S N (q.asIdeal.under R))}

/-- The finite union `A'_fin` over prime quotients of `R`. -/
abbrev relativeAssassinAprimeFin
    (R : Type u) [CommRing R] (S : Type v) [CommRing S] [Algebra R S]
    (N : Type w) [AddCommGroup N] [Module S N] : Set (PrimeSpectrum S) :=
  {q : PrimeSpectrum S |
    ∃ p : PrimeSpectrum R,
      q.asIdeal ∈ associatedPrimesOfModule S
        (relativeAssassinPrimeQuotient R S N p.asIdeal)}

end Definitions

section Comparisons

variable {R : Type u} [CommRing R]
variable {S : Type v} [CommRing S] [Algebra R S]
variable {N : Type w} [AddCommGroup N] [Module S N] [Module R N]
variable [IsScalarTower R S N]

/-- The set `B` obtained by tensoring `N` with an arbitrary `R`-module. -/
abbrev relativeAssassinB
    (R : Type u) [CommRing R] (S : Type v) [CommRing S] [Algebra R S]
    (N : Type w) [AddCommGroup N] [Module S N] [Module R N] [IsScalarTower R S N] :
    Set (PrimeSpectrum S) :=
  {q : PrimeSpectrum S |
    ∃ (M : Type (max u v w x)) (_ : AddCommGroup M) (_ : Module R M),
      q.asIdeal ∈ associatedPrimesOfModule S (N ⊗[R] M)}

/-- The set `B_fin` obtained by tensoring `N` with a finite `R`-module. -/
abbrev relativeAssassinBfin
    (R : Type u) [CommRing R] (S : Type v) [CommRing S] [Algebra R S]
    (N : Type w) [AddCommGroup N] [Module S N] [Module R N] [IsScalarTower R S N] :
    Set (PrimeSpectrum S) :=
  {q : PrimeSpectrum S |
    ∃ (M : Type (max u v w x)) (_ : AddCommGroup M) (_ : Module R M)
      (_ : Module.Finite R M),
      q.asIdeal ∈ associatedPrimesOfModule S (N ⊗[R] M)}

end Comparisons

#check @relativeAssassinPrimeQuotient

