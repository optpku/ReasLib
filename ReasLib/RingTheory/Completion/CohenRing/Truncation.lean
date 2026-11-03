/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Algebra.ZMod
public import ReasLib.RingTheory.Completion.CohenRing
public import ReasLib.RingTheory.Smooth.Quotient
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Truncated Cohen rings

This leaf records the characteristic and formal-smoothness API for quotients
of a Cohen ring by positive powers of its residue characteristic.

@stack 0329
-/

universe u

open IsLocalRing

namespace IsCohenRing

variable {Λ : Type u} [CommRing Λ] [IsCohenRing Λ]

local notation "p" => ringChar (ResidueField Λ)

end IsCohenRing
