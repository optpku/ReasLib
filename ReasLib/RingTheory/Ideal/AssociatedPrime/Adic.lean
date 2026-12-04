/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Defs
public import ReasLib.RingTheory.Ideal.AssociatedPrime.Module

/-!
# Associated primes of modules and adic completion

This module re-exports the basic theory of adic completion and the definition of
the tensor product of modules. It also re-exports the theory of associated primes
witnessed by a module element whose annihilator is the prime ideal itself.
-/

@[expose] public section

open scoped TensorProduct

universe u v w x

namespace associatedPrimesOfModule.Adic

variable {R : Type u} [CommRing R]
variable {S : Type v} [CommRing S] [Algebra R S]
variable {N : Type w} [AddCommGroup N] [Module S N] [Module R N]
variable [IsScalarTower R S N]
variable {M : Type x} [AddCommGroup M] [Module R M]

end associatedPrimesOfModule.Adic
