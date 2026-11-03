/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.AdicCompletion.LocalEquiv.Stage
public import ReasLib.RingTheory.Localization.AtPrime.ULift

/-!
# Completed Prime Localizations under Universe Lift

@stack 0523

This leaf lifts the canonical local-ring equivalence in
`ULift.atPrimeEquiv` to maximal-ideal completions and records
the dense and finite-stage computations needed by completion arguments.
-/

@[expose] public section

open IsLocalRing

universe u v

namespace ULift

variable {A : Type u} [CommRing A]

end ULift
