/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.DirectLimit.Tail
public import ReasLib.RingTheory.Algebra.TensorProduct.RightAlgebra
public import stacks_project.Chap10.Lemma_10_127_11_Tower_Local

/-!
# Lemma 10.127.11 transition tower support

@stack 00QV

This leaf contains the statement-level tensor bridge and the final packaging interface used by
the source-facing approximation entry point.
-/

@[expose] public section

open scoped TensorProduct Algebra.TensorProduct.Right

universe u

section SameUniverse

variable {R S : Type u} [CommRing R] [IsLocalRing R] [CommRing S] [IsLocalRing S]
variable (f : R →+* S) [IsLocalHom f]

end SameUniverse
