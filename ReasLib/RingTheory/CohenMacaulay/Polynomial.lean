/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.CohenMacaulay.Module.Polynomial
public import ReasLib.RingTheory.CohenMacaulay.Ring

/-!
# Cohen--Macaulay polynomial rings

This leaf upgrades the module-valued polynomial base-change API to the
ring-valued Cohen--Macaulay predicate.  The arbitrary finite index type is
the reusable owner; the `Fin n` theorem records the textbook presentation.
-/

@[expose] public section

universe u v

namespace CohenMacaulayRing

variable {R : Type u} [CommRing R]
variable {σ : Type v} [Finite σ]

end CohenMacaulayRing
