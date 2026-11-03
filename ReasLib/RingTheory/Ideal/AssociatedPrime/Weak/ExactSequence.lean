/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.Torsion.Basic
public import ReasLib.RingTheory.Ideal.AssociatedPrime.Weak
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Weakly associated primes in exact sequences

This module provides injective-map and exact-pair transport results for
`weaklyAssociatedPrimes`.
-/

universe u v w x

section

variable {R : Type u} [CommRing R]
variable {M' : Type v} [AddCommGroup M'] [Module R M']
variable {M : Type w} [AddCommGroup M] [Module R M]
variable {M'' : Type x} [AddCommGroup M''] [Module R M'']
variable {f : M' →ₗ[R] M} {g : M →ₗ[R] M''}

namespace weaklyAssociatedPrimes

end weaklyAssociatedPrimes

end
