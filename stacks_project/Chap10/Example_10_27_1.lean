/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.RingTheory.Spectrum.Prime.Basic
import StacksCheckRecall

/-!
# The spectrum of `Z[X] / (X^2 - 4)`

@stack 00EY
-/

@[expose] public section

open Polynomial PrimeSpectrum

noncomputable section

/-- The defining ideal `(X^2 - 4)` from Example 10.27.1. -/
def splitQuadraticIdeal : Ideal ℤ[X] :=
  Ideal.span ({X ^ 2 - C (4 : ℤ)} : Set ℤ[X])

/-- The ring `Z[X] / (X^2 - 4)` from Example 10.27.1. -/
abbrev splitQuadraticRing := ℤ[X] ⧸ splitQuadraticIdeal

/-- The class of `X` in `splitQuadraticRing`. -/
def splitQuadraticClass : splitQuadraticRing :=
  (Ideal.Quotient.mk splitQuadraticIdeal) X

@[stacks 00EY "canonical point object"]
#check @PrimeSpectrum

@[stacks 00EY "prime-ideal view"]
#check @Ideal.IsPrime
