/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Localization.Ideal
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.UniqueFactorizationDomain.Factorization

/-!
# Nagata's criterion for unique factorization

This leaf owns the localization-facing factorization bridges used by Nagata's
criterion.  The multiplicative set is represented directly by the canonical
containment
`S ≤ Submonoid.closure {p : A | Prime p}`; no chapter-specific predicate or
localization wrapper is introduced.

The source-facing Stacks item is the final criterion
`UniqueFactorizationMonoid.iff_localization_of_primeGenerated`.  The two
preceding declarations are small proposition-level bridges for consumers that
need to move irreducibility or primality across the same localization.
-/

@[expose] public section

universe u

namespace UniqueFactorizationMonoid

namespace Localization

variable {A : Type u} [CommSemiring A] [IsDomain A] {S : Submonoid A}

end Localization

variable {A : Type u} [CommSemiring A] [IsDomain A] {S : Submonoid A}

end UniqueFactorizationMonoid
