/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Ideal.Height
public import ReasLib.RingTheory.Ideal.Principal
public import ReasLib.RingTheory.Normal.Local
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Reduced principal quotients of normal local domains

This leaf owns the existence of reduced principal hypersurface sections in a
Noetherian normal local domain.  Finite families of height-one primes are
represented by a `Finset` of prime-spectrum points, so distinctness is carried
by the collection rather than by a separate proof parameter.

@stack 0AXH
@stack 0AXI
-/

universe u

open IsLocalRing

namespace IsNormalRing

namespace ReducedPrincipalQuotient

variable {R : Type u} [CommRing R]
variable [IsNoetherianRing R] [IsLocalRing R] [IsNormalRing R]

-- Proof strategy: choose a nonzero element in all primes of `ps` and complete
-- it to a stable two-parameter system.  Among admissible deep perturbations,
-- maximize the number of height-one branches of the principal ideal; the
-- one-dimensional branch-count bound makes this finite.  A symbolic-power
-- correction at the DVR localizations would otherwise increase the count, so
-- every branch has order one and the principal quotient is reduced.

-- Proof strategy: enumerate the minimal primes over `principalIdeal a`; the
-- principal ideal theorem makes them height one.  Apply `exists_mem_heightOne`
-- to this finite family.  The resulting `c` belongs to every minimal prime over
-- `(a)`, hence to its radical; `Ideal.mem_radical_iff` supplies `n` with
-- `c ^ n ∈ (a)`, which is the required divisibility.

-- Proof strategy: apply `exists_dvd_pow` to the underlying ring element of
-- `a`; the maximal-ideal packaging adds no further obligation.

end ReducedPrincipalQuotient

end IsNormalRing
