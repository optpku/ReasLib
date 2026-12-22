/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.RingTheory.DividedPowers.DPMorphism

/-! # Divided powers with shifted indices

Negative indices contribute zero in both square-zero and bilinear extensions.
-/

@[expose] public section

universe u

namespace DividedPowers

variable {A : Type u} [CommRing A]

/-- The predecessor divided power, with the negative index convention interpreted as zero. -/
def dpowPred {I : Ideal A} (gamma : DividedPowers I) (n : ℕ) (x : A) : A :=
  if n = 0 then 0 else gamma.dpow (n - 1) x

/-- The twice-predecessor divided power, with negative indices interpreted as zero. -/
def dpowPredTwo {I : Ideal A} (gamma : DividedPowers I) (n : ℕ) (x : A) : A :=
  if n < 2 then 0 else gamma.dpow (n - 2) x

end DividedPowers
