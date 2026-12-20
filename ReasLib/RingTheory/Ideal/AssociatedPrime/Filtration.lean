/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Module.LocalizedModule.AtPrime
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.Support
public import ReasLib.RingTheory.Ideal.AssociatedPrime.ExactSequence
public import ReasLib.RingTheory.Ideal.AssociatedPrime.Quotient
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Localization
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Prime Filtrations of Modules

A prime filtration is a finite relation series of submodules whose successive quotients are
linearly equivalent to prime quotients `R ⧸ p`.  The API below exposes its factors, support,
multiplicities, and associated-prime consequences without choosing an enumeration of the primes.
-/

universe u v w

open PrimeSpectrum RelSeries Submodule

namespace Module

section

variable (R : Type u) [CommRing R]
variable (M : Type v) [AddCommGroup M] [Module R M]

/-- Lemma 10.62.1 (Tag 00L0): a prime filtration is a finite submodule series whose successive
quotients are prime quotients of the base ring. -/
@[stacks 00L0]
abbrev PrimeFiltration :=
  RelSeries {(N₁, N₂) : Submodule R M × Submodule R M |
    N₁.IsQuotientEquivQuotientPrime N₂}

end

namespace PrimeFiltration

section

variable {R : Type u} [CommRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]

/-- The `i`-th successive quotient of a prime filtration. -/
abbrev successiveQuotient (s : PrimeFiltration R M) (i : Fin s.length) :=
  (s i.succ) ⧸ (s i.castSucc).submoduleOf (s i.succ)

/-- The prime points occurring as successive quotients of a prime filtration. -/
def primeFactors (s : PrimeFiltration R M) : Set (PrimeSpectrum R) :=
  {p | ∃ i : Fin s.length,
      Nonempty (s.successiveQuotient i ≃ₗ[R] R ⧸ p.asIdeal)}

/-- The number of stages of `s` whose quotient is linearly equivalent to `R ⧸ p`. -/
noncomputable def multiplicity (s : PrimeFiltration R M) (p : PrimeSpectrum R) : ℕ :=
  Set.ncard {i : Fin s.length |
    Nonempty (s.successiveQuotient i ≃ₗ[R] R ⧸ p.asIdeal)}

/-- The stage after an old index of `s.snoc N` is the corresponding stage of `s`. -/
@[simp]
theorem snoc_castSucc_succ
    (s : PrimeFiltration R M) {N : Submodule R M}
    (hrel : s.last.IsQuotientEquivQuotientPrime N) (i : Fin s.length) :
    s.snoc N hrel i.castSucc.succ = s i.succ :=
  (congrArg (s.snoc N hrel) (Fin.succ_castSucc i)).trans (RelSeries.snoc_castSucc _ _ _ _)

/-- The transport of a quotient `B ⧸ A` of submodules of `M` along equalities `A = A'` and
`B = B'`. -/
def _root_.Submodule.submoduleOfQuotEquivOfEq {A A' B B' : Submodule R M}
    (hA : A = A') (hB : B = B') :
    (B ⧸ A.submoduleOf B) ≃ₗ[R] (B' ⧸ A'.submoduleOf B') :=
  Submodule.Quotient.equiv _ _ (LinearEquiv.ofEq B B' hB) (by subst hA hB; ext; simp)

/-- The transport `Submodule.submoduleOfQuotEquivOfEq` sends the class of `x` to the class of
`x`. -/
@[simp]
theorem _root_.Submodule.submoduleOfQuotEquivOfEq_mk {A A' B B' : Submodule R M}
    (hA : A = A') (hB : B = B') (x : B) :
    Submodule.submoduleOfQuotEquivOfEq hA hB (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (LinearEquiv.ofEq B B' hB x) := rfl

/-- Lemma 10.62.1 (Tag 00L0), filtration extension: earlier successive quotients are unchanged
when a final prime-quotient step is adjoined.  The equivalence is the identity transport along
the stage equalities of `RelSeries.snoc`. -/
def successiveQuotientSnocCastSuccEquiv
    (s : PrimeFiltration R M) {N : Submodule R M}
    (hrel : s.last.IsQuotientEquivQuotientPrime N) (i : Fin s.length) :
    successiveQuotient (s.snoc N hrel) i.castSucc ≃ₗ[R] s.successiveQuotient i :=
  Submodule.submoduleOfQuotEquivOfEq (RelSeries.snoc_castSucc s N hrel i.castSucc)
    (snoc_castSucc_succ s hrel i)

/-- The earlier-stage transport of `s.snoc N` sends the class of `x` to the class of `x`. -/
@[simp]
theorem successiveQuotientSnocCastSuccEquiv_mk
    (s : PrimeFiltration R M) {N : Submodule R M}
    (hrel : s.last.IsQuotientEquivQuotientPrime N) (i : Fin s.length)
    (x : s.snoc N hrel i.castSucc.succ) :
    successiveQuotientSnocCastSuccEquiv s hrel i (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (LinearEquiv.ofEq _ _ (snoc_castSucc_succ s hrel i) x) := rfl

/-- The last successive quotient of `s.snoc N` is the newly adjoined quotient `N / s.last`,
via the identity transport along the stage equalities of `RelSeries.snoc`. -/
def successiveQuotientSnocLastEquiv
    (s : PrimeFiltration R M) {N : Submodule R M}
    (hrel : s.last.IsQuotientEquivQuotientPrime N) :
    successiveQuotient (s.snoc N hrel) (Fin.last s.length) ≃ₗ[R]
      (N ⧸ s.last.submoduleOf N) :=
  Submodule.submoduleOfQuotEquivOfEq (RelSeries.snoc_castSucc s N hrel (Fin.last _))
    (RelSeries.last_snoc' s N hrel)

/-- The last-stage transport of `s.snoc N` sends the class of `x` to the class of `x`. -/
@[simp]
theorem successiveQuotientSnocLastEquiv_mk
    (s : PrimeFiltration R M) {N : Submodule R M}
    (hrel : s.last.IsQuotientEquivQuotientPrime N)
    (x : s.snoc N hrel (Fin.last s.length).succ) :
    successiveQuotientSnocLastEquiv s hrel (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (LinearEquiv.ofEq _ _ (RelSeries.last_snoc' s N hrel) x) := rfl

end

end PrimeFiltration

end Module
