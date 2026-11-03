/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Ideal.AssociatedPrime.Module
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Empty sets of associated primes

This file owns the Noetherian criterion saying that associated primes detect the
zero module.  It keeps Mathlib's radical-based `associatedPrimes` as the canonical
general interface and gives `associatedPrimesOfModule` the corresponding
exact-annihilator criteria.

## API design

The canonical theorem is stated at the `CommSemiring`/`AddCommMonoid` level supported
by Mathlib.  The exact-annihilator companions stay at `CommRing`/`AddCommGroup`, which
is the minimal layer of `associatedPrimesOfModule`.  The iff is oriented set-first as
`eq_empty_iff_subsingleton`, following the `Set.eq_empty_iff_*` family; its explicit
`Subsingleton M` right-hand side lets callers use a proof without installing a local
instance.  Separate class-driven empty and nonempty lemmas remain convenient when
those structures are already ambient.
-/

@[expose] public section

universe u v

namespace associatedPrimes

variable {R : Type u} [CommSemiring R] [IsNoetherianRing R]
variable {M : Type v} [AddCommMonoid M] [Module R M]

end associatedPrimes

namespace associatedPrimesOfModule

variable {R : Type u} [CommRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]

variable [IsNoetherianRing R]

end associatedPrimesOfModule
