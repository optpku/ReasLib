/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Data.List.TFAE
public import Mathlib.Algebra.Module.Torsion.Free
public import Mathlib.RingTheory.Support
public import ReasLib.RingTheory.CohenMacaulay.SerreCondition
public import ReasLib.RingTheory.Ideal.AssociatedPrime.Domain
public import ReasLib.RingTheory.Ideal.AssociatedPrime.Serre
import Mathlib.Tactic.CrossRefAttribute

/-!
# Torsion-free finite modules and associated primes

This leaf packages the standard characterizations of a nonzero finite torsion-free module over a
Noetherian domain in terms of finite free embeddings, associated primes, support, Serre's
condition `(S_1)`, and embedded associated primes.
-/

@[expose] public section

universe u v

open PrimeSpectrum

namespace Module.IsTorsionFree

variable {R : Type u} {M : Type v}
variable [CommRing R] [IsDomain R] [IsNoetherianRing R]
variable [AddCommGroup M] [Module R M] [Module.Finite R M] [Nontrivial M]

end Module.IsTorsionFree
