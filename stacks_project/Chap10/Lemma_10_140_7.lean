/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Smooth.AtPrime.CharZero
import StacksCheckRecall

/-!
# Smoothness at a prime in characteristic zero

@stack 00TX
-/

@[expose] public section

@[stacks 00TX "Kaehler-regularity support"]
#check @KaehlerDifferential.isRegular_of_exists_linearMap_D_eq_one
