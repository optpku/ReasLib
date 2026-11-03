/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.DividedPowers.SubDPIdeal
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.DividedPowers.Extension

@[expose] public section

/-!
# Quotients of Divided-Power Ideals

This module relates sub-divided-power ideals to extension of divided powers along quotient maps.
-/

universe u

namespace DividedPowers

variable {A : Type u} [CommRing A] {I : Ideal A}

end DividedPowers
