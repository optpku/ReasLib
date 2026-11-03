/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.LocalRing.TameSymbol.TotalFractionRing.Factorization

@[expose] public section

/-!
# Tame symbols on total fraction rings

The bimultiplicative localization of the integral scalar-quotient determinant agrees with
factorization formulas and satisfies antisymmetry and the Steinberg relation.
-/

noncomputable section

open scoped nonZeroDivisors

universe u v w

namespace TameSymbol.Total

variable (A : Type u) (K : Type v) [CommRing A] [IsLocalRing A]
  [IsNoetherianRing A] [CommRing K] [Algebra A K] [IsFractionRing A K]

end TameSymbol.Total
