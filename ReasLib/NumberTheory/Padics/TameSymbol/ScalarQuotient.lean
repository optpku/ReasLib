/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.NumberTheory.Padics.RingHoms
public import ReasLib.RingTheory.LocalRing.TameSymbol.DiscreteValuationRing.Determinant

@[expose] public section

/-!
# Scalar-quotient determinants of p-adic prime-power units

This module computes the scalar-quotient determinant and tame symbol of products of
powers of a prime with units in the p-adic integers.
-/

noncomputable section

open CategoryTheory
open CategoryTheory.TwoPeriodicEndomorphism
open scoped nonZeroDivisors Pointwise

namespace PadicInt.TwoPeriodic

variable (p : ℕ) [Fact p.Prime]

end PadicInt.TwoPeriodic
