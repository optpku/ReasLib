/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.GroupTheory.MonoidLocalization.Maps
public import ReasLib.Algebra.Homology.CochainComplex.TwoPeriodic.ScalarQuotient.Determinant
public import ReasLib.RingTheory.LocalRing.TameSymbol.DiscreteValuationRing.Formula

@[expose] public section

/-!
# Determinant construction of the tame symbol of a discrete valuation ring

The scalar-quotient determinant on nonzerodivisors is extended multiplicatively in both
variables to the units of an arbitrary fraction field of a discrete valuation ring.
-/

noncomputable section

open scoped nonZeroDivisors

universe u v

namespace DVR.TameSymbol

variable (A : Type u) (K : Type v) [CommRing A] [IsDomain A]
  [IsDiscreteValuationRing A] [Field K] [Algebra A K] [IsFractionRing A K]

end DVR.TameSymbol
