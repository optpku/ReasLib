/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.RingTheory.DedekindDomain.Dvr
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Prime-ideal factorizations in Dedekind domains

This file separates finite prime-ideal factorizations from the Dedekind-domain characterization
that they induce.  The factorization predicates are available over commutative semirings, while
the source-facing Dedekind predicate is connected to Mathlib's canonical `IsDedekindDomain` and
`IsDedekindDomainDvr` owners.
-/

@[expose] public section

universe u

namespace Ideal

variable {R : Type u} [CommSemiring R]

/-- A multiset is a prime factorization of an ideal when all of its entries are nonzero prime
ideals and their product is the given ideal. -/
@[stacks 034W "prime factorization"]
def IsPrimeFactorization (I : Ideal R) (f : Multiset (Ideal R)) : Prop :=
  (∀ P ∈ f, P ≠ ⊥ ∧ P.IsPrime) ∧ f.prod = I

namespace IsPrimeFactorization

end IsPrimeFactorization

/-- Every nonzero ideal has a unique multiset factorization into nonzero prime ideals. -/
@[stacks 034W "unique prime factorization"]
def HasUniquePrimeFactorization (R : Type u) [CommSemiring R] : Prop :=
  ∀ I : Ideal R, I ≠ ⊥ → ∃! f : Multiset (Ideal R), I.IsPrimeFactorization f

namespace HasUniquePrimeFactorization

end HasUniquePrimeFactorization

end Ideal

/-- Definition 10.120.14 (Stacks `034W`): a Dedekind domain, expressed by unique
factorization of every nonzero ideal into nonzero prime ideals. -/
@[stacks 034W]
def IsDedekindDomainByFactorization (R : Type u) [CommRing R] : Prop :=
  IsDomain R ∧ Ideal.HasUniquePrimeFactorization R

namespace IsDedekindDomain

variable {R : Type u} [CommRing R] [IsDedekindDomain R]

open UniqueFactorizationMonoid

end IsDedekindDomain

namespace IsDedekindDomainByFactorization

variable {R : Type u} [CommRing R]

end IsDedekindDomainByFactorization

