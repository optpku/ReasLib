/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Monoidal.Tor
public import ReasLib.RingTheory.AdicCompletion.Noetherian
public import ReasLib.RingTheory.Flatness.Tor
import Mathlib.Tactic.CrossRefAttribute

/-!
# Flatness of completed modules from a first-Tor criterion

This leaf owns the module-flatness clause of the adic completion criterion.  Noetherianity of the
completed ring is already provided independently by `AdicCompletion.isNoetherianRing`.

@stack 0AGW
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AdicCompletion

variable {R : Type u} [CommRing R]
variable {I : Ideal R}
variable {M : Type u} [AddCommGroup M] [Module R M]

end AdicCompletion
