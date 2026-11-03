/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.Tactic.CrossRefAttribute

/-!
# Lifting maps from finitely presented modules to flat modules

This leaf characterizes flatness by the lifting property of maps from
finitely presented modules along surjective linear maps.

@stack 058F
-/

@[expose] public section

universe u v w x

namespace Module.Flat

variable {R : Type u} [CommRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]

end Module.Flat
