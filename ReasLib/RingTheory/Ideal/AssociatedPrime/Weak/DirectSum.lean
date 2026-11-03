/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Data.Finsupp.Basic
public import ReasLib.RingTheory.Ideal.AssociatedPrime.Weak.ExactSequence
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Weakly associated primes of direct sums

The tensor-product proof of scalar-extension statements repeatedly reduces to
finitely supported families of a module.  These two inclusions expose that
reduction at the owner level, without committing consumers to a chosen basis
or to a recursive proof over `Option`.
-/

universe u v

section

variable {R : Type u} [CommRing R]

namespace weaklyAssociatedPrimes

end weaklyAssociatedPrimes

end
