/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.LocalRing.TameSymbol.TotalFractionRing
public import ReasLib.RingTheory.LocalRing.Finite
public import Mathlib.Algebra.BigOperators.Finprod
public import ReasLib.Algebra.Module.IdealPower.Predicate
public import ReasLib.RingTheory.Ideal.AssociatedPrime.Module

@[expose] public section

/-!
# Tame symbols in finite extensions

This leaf relates the integral tame symbol over a one-dimensional local ring to the symbols
over the maximal localizations of a finite algebra.
-/

noncomputable section

open IsLocalRing
open scoped BigOperators nonZeroDivisors

universe u v

namespace TameSymbol.Total

end TameSymbol.Total

end
