/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Ideal.Over
public import ReasLib.RingTheory.Ideal.AssociatedPrime.Module

/-!
# Imports for associated primes under restriction of scalars

This module re-exports the theory of ideals lying over ideals of a base ring and
the theory of exact-annihilator associated primes. The latter includes the fact
that contracting an exact associated prime along an algebra map gives an exact
associated prime of the module with scalars restricted to the base ring.
-/

@[expose] public section

universe u v w x

namespace associatedPrimesOfModule.Restriction

end associatedPrimesOfModule.Restriction
