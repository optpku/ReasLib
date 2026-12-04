/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Module.FinitePresentation
public import ReasLib.RingTheory.Ideal.AssociatedPrime.Weak
public import ReasLib.RingTheory.RingHom.Fiber.Module

@[expose] public section

/-!
# Weakly associated primes and module fibers

This module brings together weakly associated primes, finite presentation of
modules, and module base change to residue-field fibers. Over a prime of the
base ring, tensoring a module with the fiber algebra is canonically equivalent
to tensoring it over the base ring with the residue field at that prime.
-/

open scoped TensorProduct Algebra.TensorProduct.Right

universe u v w x

namespace weaklyAssociatedPrimes.Fiber

end weaklyAssociatedPrimes.Fiber
