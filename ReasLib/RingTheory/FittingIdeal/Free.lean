/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.FittingIdeal.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Fitting ideals of finite free modules

The intrinsic Fitting ideals of `Fin n -> R` are the zero ideal below rank `n` and the unit ideal
from rank `n` onward.

@stack 07ZB
-/

@[expose] public section

universe u

namespace FittingIdeal

variable (R : Type u) [CommRing R]

end FittingIdeal
