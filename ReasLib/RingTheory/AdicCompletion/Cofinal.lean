/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.AdicCompletion.Algebra

/-!
# Cofinal adic filtrations

A power containment between two ideals induces a comparison map between their
adic completions.  Mutual positive-power containments identify the two
completions and preserve adic completeness.

@stack 0319
-/

@[expose] public section

noncomputable section

universe u v

namespace AdicCompletion

variable {R : Type u} [CommRing R]
variable (A B : Ideal R) (M : Type v) [AddCommGroup M] [Module R M]

end AdicCompletion
