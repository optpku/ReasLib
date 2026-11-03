/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.DividedPowers.TrivSqZeroExt
public import Mathlib.RingTheory.DividedPowers.SubDPIdeal

@[expose] public section

universe u v

namespace DividedPowers.TrivSqZeroExt

variable {B : Type u} {M : Type v}
variable [CommRing B] [AddCommGroup M] [Module B M]
variable [Module Bᵐᵒᵖ M] [IsCentralScalar B M]

end DividedPowers.TrivSqZeroExt
