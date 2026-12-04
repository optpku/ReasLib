/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.LocalCohomology
public import Mathlib.RingTheory.LocalRing.Defs
public import ReasLib.RingTheory.Ideal.MinimalPrime.TopDimension

/-!
# Local cohomology over local rings

This module re-exports Mathlib's local cohomology and local ring definitions,
along with the ReasLib definition of top-dimensional minimal primes. These are
the minimal primes whose quotient has the same Krull dimension as the ambient ring.
-/

@[expose] public section

universe u

namespace localCohomology

end localCohomology
