/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.AdicCompletion.Basic
public import ReasLib.LinearAlgebra.UniversallyInjective
public import ReasLib.RingTheory.Ideal.AssociatedPrime.BaseChange.Flat
public import ReasLib.RingTheory.Ideal.AssociatedPrime.BaseChange.Flat.Contraction
public import ReasLib.RingTheory.Ideal.AssociatedPrime.Relative

/-!
# Adic completion, universal injectivity, and associated primes

This module re-exports the basic theory of adic completion and universal
injectivity of linear maps, whose injectivity persists after tensoring
with any module. It also re-exports results on associated primes under flat
base change, including contraction, and the theory of relative associated primes.
-/

@[expose] public section

open scoped TensorProduct

universe u v w z

namespace AdicCompletion

end AdicCompletion
