/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.DirectSumDevissage.FinitePresentation
public import ReasLib.RingTheory.Ideal.AssociatedPrime.DirectSum

@[expose] public section

/-!
# Exact associated primes over Henselian local rings

This module records how exact associated primes of tensor products interact
with the maximal ideal of a Henselian local base ring.
-/

open scoped DirectSum TensorProduct Algebra.TensorProduct.Right

universe u v w x

namespace associatedPrimesOfModule.Henselian

variable {R : Type u} [CommRing R] [HenselianLocalRing R]
variable {S : Type v} [CommRing S] [Algebra R S]
variable {N : Type w} [AddCommGroup N] [Module S N] [Module R N]
variable [IsScalarTower R S N]
variable {M : Type x} [AddCommGroup M] [Module R M]

end associatedPrimesOfModule.Henselian
