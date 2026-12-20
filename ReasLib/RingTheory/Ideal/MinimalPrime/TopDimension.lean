/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
public import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Top-dimensional minimal primes

The top-dimensional locus among the minimal primes is a canonical set of
ideals.  Naming it avoids rebuilding the same set comprehension in
equidimensionality and Hilbert--Samuel arguments.

@stack 0BWX
-/

universe u

namespace minimalPrimes

/-- The minimal primes whose quotient has the same Krull dimension as the
ambient ring. -/
@[stacks 0BWX "top-dimensional minimal primes"]
def topDim (R : Type u) [CommRing R] : Set (Ideal R) :=
  {p | p ∈ _root_.minimalPrimes R ∧ ringKrullDim (R ⧸ p) = ringKrullDim R}

end minimalPrimes
