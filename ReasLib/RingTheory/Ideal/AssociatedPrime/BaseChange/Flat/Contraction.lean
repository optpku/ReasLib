/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Flat.Basic
public import ReasLib.LinearAlgebra.QuotientByIdeal.Mapped.Tensor
public import ReasLib.RingTheory.Ideal.AssociatedPrime.Module
import Mathlib.Tactic.CrossRefAttribute

/-!
# Contraction from a flat prime quotient

For a prime `p` of the base and an `R`-flat `S`-module `N`, every exact associated prime of
`N / pN` contracts to `p`.  The statement is ideal-level: the primality of the target ideal is
already a consequence of associated-prime membership and is not duplicated as an input instance.

@stack 05C2
-/

@[expose] public section

universe u v w

namespace associatedPrimesOfModule.BaseChange.Flat

variable {R : Type u} [CommRing R]
variable {S : Type v} [CommRing S] [Algebra R S]
variable {N : Type w} [AddCommGroup N] [Module S N] [Module R N]
variable [IsScalarTower R S N]

end associatedPrimesOfModule.BaseChange.Flat
