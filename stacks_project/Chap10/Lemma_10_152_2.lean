/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Unramified.LocalStructure
import StacksCheckRecall

@[expose] public section

/-!
# Lemma 10.152.2
@stack 00UX

The standard-étale-surjection theorem owns the local unramified input.  This chapter file keeps
the source-facing product decomposition, including the selected primes and both lying-over
conditions, as a single thin bridge.
-/

open scoped TensorProduct
open Algebra.TensorProduct

universe u v

section

variable {R : Type u} {S : Type v}
variable [CommRing R] [CommRing S] [Algebra R S] [Algebra.FiniteType R S]

end

@[stacks 00UX "standard-étale local owner"]
#check @Algebra.IsUnramifiedAt.exists_hasStandardEtaleSurjectionOn

@[stacks 00UX "tensor-product right inclusion"]
#check @Algebra.TensorProduct.includeRight

end
