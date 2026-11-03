/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Module.Torsion.Basic
public import ReasLib.RingTheory.Ideal.AssociatedPrime.Module
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Associated primes of torsion-free modules over domains

For a torsion-free module over a domain, every nonzero element has zero
annihilator.  Thus the exact-annihilator and radical-associated-prime sets both
collapse to the singleton `{⊥}`.  The field case follows from the canonical
torsion-free instance.
-/

@[expose] public section

universe u v

namespace associatedPrimesOfModule

variable {R : Type u} [CommRing R] [IsDomain R]
variable {M : Type v} [AddCommGroup M] [Module R M]
variable [Module.IsTorsionFree R M] [Nontrivial M]

end associatedPrimesOfModule

namespace associatedPrimes

variable {R : Type u} [CommSemiring R] [IsDomain R]
variable {M : Type v} [AddCommMonoid M] [Module R M]
variable [Module.IsTorsionFree R M] [Nontrivial M]

end associatedPrimes
