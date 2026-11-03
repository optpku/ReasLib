/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.CohenMacaulay.Module.AssociatedPrime
public import ReasLib.RingTheory.Depth.RegularSequence
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Principal Quotients of Cohen--Macaulay Modules

This leaf owns the local one-step criterion for a principal quotient of a
Cohen--Macaulay module.  It separates the membership, regularity,
Cohen--Macaulayness, and depth conclusions so applications can use precisely
the part they need.
-/

@[expose] public section

open IsLocalRing
open scoped ENat Pointwise

universe u v

namespace Module.CohenMacaulay.QuotSMulTop

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]

end Module.CohenMacaulay.QuotSMulTop
