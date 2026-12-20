/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.TrivSqZeroExt.Ideal
public import Mathlib.RingTheory.DividedPowers.DPMorphism

/-!
# Divided power data for trivial square-zero extensions

The inverse image of an ideal `I` along the projection `A ⊕ M → A` consists of
all pairs whose first coordinate lies in `I`. For a divided power structure
`γ` on `I`, this module also defines the shifted operation that takes the
`(n - 1)`st divided power for `n > 0` and returns zero for `n = 0`.
-/

@[expose] public section

universe u v

namespace DividedPowers

namespace TrivSqZeroExt

variable {A : Type u} {M : Type v}
variable [CommRing A] [AddCommGroup M] [Module A M]
variable [Module Aᵐᵒᵖ M] [IsCentralScalar A M]

/-- The ideal in `TrivSqZeroExt A M` whose first coordinate lies in `I`. -/
def ideal (M : Type v) [AddCommGroup M] [Module A M]
    [Module Aᵐᵒᵖ M] [IsCentralScalar A M] (I : Ideal A) : Ideal (TrivSqZeroExt A M) :=
  I.comap (TrivSqZeroExt.fstHom A A M).toRingHom

/-- The predecessor divided power, with index zero interpreted as zero. -/
def dpowPred {I : Ideal A} (gamma : DividedPowers I) (n : ℕ) (x : A) : A :=
  if n = 0 then 0 else gamma.dpow (n - 1) x

end TrivSqZeroExt

end DividedPowers
