/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.TensorProduct.Basic

import Mathlib.Tactic.CrossRefAttribute

/-!
# Split polynomial presentations after finite free base change

A finite algebra acquires a presentation by split one-variable relations after an injective finite
free extension of the base ring.

@stack 0531
-/

@[expose] public section

universe u v

open scoped TensorProduct

namespace Algebra

variable {R : Type u} {S : Type v}
variable [CommRing R] [CommRing S] [Algebra R S] [Module.Finite R S]

end Algebra
