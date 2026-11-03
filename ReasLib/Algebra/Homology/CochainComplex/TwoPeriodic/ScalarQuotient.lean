/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Regular.SMul
public import Mathlib.Algebra.Ring.NonZeroDivisors
public import Mathlib.RingTheory.QuotSMulTop
public import ReasLib.Algebra.Homology.CochainComplex.TwoPeriodic.Quotient

/-!
# Scalar Two-Periodic Complexes on Quotient Modules

This file specializes the quotient-by-composite-range construction to scalar multiplication
endomorphisms.
-/

@[expose] public section

open CategoryTheory
open scoped Pointwise nonZeroDivisors

universe u v

namespace CategoryTheory.TwoPeriodicEndomorphism

variable {A : Type u} [CommRing A]

end CategoryTheory.TwoPeriodicEndomorphism
