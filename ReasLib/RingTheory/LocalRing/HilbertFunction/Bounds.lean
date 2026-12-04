/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.LocalRing.HilbertFunction

/-!
# Imports for bounds on local Hilbert functions

This module re-exports the relation ideal for the associated graded ring
presentation determined by two elements of the maximal ideal. The ideal
consists of the polynomials over the residue field that vanish under the
presentation map.
-/

@[expose] public section

universe u

namespace IsLocalRing

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

end IsLocalRing
