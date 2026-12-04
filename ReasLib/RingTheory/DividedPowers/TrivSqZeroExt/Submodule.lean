/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.DividedPowers.TrivSqZeroExt
public import Mathlib.RingTheory.DividedPowers.SubDPIdeal

/-!
# Divided-power subideals and trivial square-zero extensions

This module re-exports the pullback of an ideal along the first projection from a trivial
square-zero extension and the predecessor divided-power operation. It also makes available
Mathlib's theory of subideals equipped with compatible divided powers.
-/

@[expose] public section

universe u v

namespace DividedPowers.TrivSqZeroExt

variable {B : Type u} {M : Type v}
variable [CommRing B] [AddCommGroup M] [Module B M]
variable [Module Bᵐᵒᵖ M] [IsCentralScalar B M]

end DividedPowers.TrivSqZeroExt
