/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.RingTheory.AdicCompletion.Completeness
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Congruence in an adic completion

This leaf relates membership in the extended powers of the defining ideal to
equality after evaluation at a finite quotient stage.

@stack 05GG
@stack 0AH5
-/

universe u

namespace AdicCompletion

/-- The extension of `I ^ n` to the `I`-adic completion. -/
@[stacks 0AH5 "extended ideal power in an adic completion"]
noncomputable def extendedIdealPow
    {R : Type u} [CommRing R] (I : Ideal R) (n : ℕ) :
    Ideal (AdicCompletion I R) :=
  Ideal.map (algebraMap R (AdicCompletion I R)) (I ^ n)

end AdicCompletion
