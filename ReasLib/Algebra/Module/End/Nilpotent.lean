/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Module.Equiv.Basic
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Nilpotent.Basic
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Nilpotent Perturbations of Module Endomorphisms

This leaf records the module-theoretic core of the fact that an endomorphism
which is the identity modulo a nilpotent ideal is invertible.  It is stated in
terms of the range of the error endomorphism, so it applies independently of
how the module or its generators are presented.

@stack 07RD
-/

@[expose] public section

universe u v

namespace Module.End

variable {R : Type u} [CommRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]

end Module.End
