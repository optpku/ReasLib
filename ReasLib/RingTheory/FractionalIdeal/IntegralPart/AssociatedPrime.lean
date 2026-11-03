/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.FractionalIdeal.IntegralPart
public import ReasLib.RingTheory.Ideal.AssociatedPrime.Embedded
public import ReasLib.RingTheory.Normal.Serre
import Mathlib.Tactic.CrossRefAttribute

/-!
# Associated primes of integral parts of fractional ideals

These statements are owned by the contracted fractional ideal, not by a chosen presentation
`R ∩ xR`.  They apply to any principal fractional ideal in any chosen fraction-field model.

@stack 031T
-/

@[expose] public section

noncomputable section

open scoped nonZeroDivisors

universe u v

namespace FractionalIdeal.IntegralPart.Quotient

variable {R : Type u} {K : Type v}
variable [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsNormalRing R]
variable [Field K] [Algebra R K] [IsFractionRing R K]

end FractionalIdeal.IntegralPart.Quotient
