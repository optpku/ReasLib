/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Units and the Jacobson radical of an adic completion

@stack 05GI

This leaf owns the unit-detection API for the first quotient of an adic
completion and its Jacobson-radical consequences. No finite-generation
hypothesis on the ideal is needed.
-/

universe u

namespace AdicCompletion

variable {R : Type u} [CommRing R] (I : Ideal R)

end AdicCompletion
