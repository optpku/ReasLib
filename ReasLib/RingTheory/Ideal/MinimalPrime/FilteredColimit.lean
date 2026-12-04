/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.CommRingCat.FilteredColimit
public import ReasLib.RingTheory.Ideal.MinimalPrime.Cardinality

/-!
# Filtered colimits and minimal primes

This module re-exports constructions for filtered colimits of commutative rings,
including concrete representatives and the algebra structures supplied by the
colimit cocone. It also brings in the API on cardinality and finiteness of
minimal primes under injective ring maps.
-/

@[expose] public section

open CategoryTheory Limits

universe u v

namespace minimalPrimes

end minimalPrimes
