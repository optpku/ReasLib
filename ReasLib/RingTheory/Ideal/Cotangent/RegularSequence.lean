/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.CohenMacaulay.RegularSequence
public import ReasLib.RingTheory.Ideal.Cotangent.Generation

@[expose] public section

/-!
# Cotangent Generators and Regular Sequences

@stack 00SC

This leaf combines the ideal-theoretic cotangent-generation bridge with the
local Cohen--Macaulay expected-codimension criterion.
-/

universe u

namespace Ideal.Cotangent

variable {R : Type u} [CommRing R]

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
variable [Module.CohenMacaulay R R]

end Ideal.Cotangent
