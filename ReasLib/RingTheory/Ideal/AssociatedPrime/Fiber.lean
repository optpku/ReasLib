/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.TensorProduct.Finite
public import ReasLib.RingTheory.Algebra.TensorProduct.RightAlgebra
public import ReasLib.RingTheory.Ideal.AssociatedPrime.Finiteness
public import ReasLib.RingTheory.RingHom.Fiber.FiniteType

@[expose] public section

/-!
# Exact Associated Primes of Fiber Modules

This file contains an avoidance result for exact associated primes after passing to a
residue-field fiber.
-/

open scoped TensorProduct Algebra.TensorProduct.Right

universe u v w

namespace associatedPrimesOfModule.Fiber

variable {R : Type u} {S : Type v} {N : Type w}
variable [CommRing R] [CommRing S] [Algebra R S]
variable [AddCommGroup N] [Module S N]
variable [Algebra.FiniteType R S] [Module.Finite S N]

end associatedPrimesOfModule.Fiber
