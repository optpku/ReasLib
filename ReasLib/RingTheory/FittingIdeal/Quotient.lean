/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Finiteness.Prod
public import ReasLib.RingTheory.FittingIdeal.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Fitting ideals of quotient modules

@stack 0H73

This leaf records the elementary quotient and two-factor product calculations for intrinsic
Fitting ideals.
-/

@[expose] public section

open scoped FittingIdeal

universe u

namespace FittingIdeal

variable {R : Type u} [CommRing R]

end FittingIdeal
