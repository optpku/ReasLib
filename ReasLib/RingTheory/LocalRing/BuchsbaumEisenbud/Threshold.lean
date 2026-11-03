/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.LocalRing.BuchsbaumEisenbud
import Mathlib.Tactic.CrossRefAttribute

/-!
# Threshold for unit rank-minor ideals

For an exact bounded finite-free complex over a Noetherian local ring, the
indices at which the expected rank-minor ideal is the unit ideal form a
terminal interval.

@stack 0GLM
-/

@[expose] public section

universe u

namespace FiniteFreeComplex

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
variable {e : ℕ}

end FiniteFreeComplex
