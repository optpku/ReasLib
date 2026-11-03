/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Data.Countable.Basic
public import Mathlib.Data.Set.Countable
public import ReasLib.RingTheory.Flatness.MittagLeffler.PowerSeries
import StacksCheckRecall

@[expose] public section

/-!
# Remark 10.93.2

@stack 059Y

The `ℤ`-module `ℤ⟦X⟧` is flat and Mittag--Leffler but not projective. The obstruction is the
source's explicit submodule of power series whose coefficients are eventually divisible by every
power of a fixed prime.
-/

namespace Module

open scoped PowerSeries

/-- A formal power series over `ℤ` has an eventually `p`-adically divisible tail when, for every
positive exponent, only finitely many coefficients fail to be divisible by that power of `p`. -/
def HasPAdicallyDivisibleTail (p : ℕ) (f : ℤ⟦X⟧) : Prop :=
  ∀ m : ℕ, Set.Finite {i : ℕ | ¬ ((p : ℤ) ^ (m + 1) ∣ PowerSeries.coeff i f)}

/- Remark 10.93.2 (1): integer power series are flat over `ℤ`. -/

/- Remark 10.93.2 (2): integer power series are Mittag--Leffler over `ℤ`. -/

end Module

