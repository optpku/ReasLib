/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.RegularLocalRing.Parameters
public import ReasLib.RingTheory.Ideal.AssociatedPrime.Embedded
public import Mathlib.RingTheory.Artinian.Defs

/-!
# Local algebra imports for dimension one

This module re-exports systems of parameters in local rings, embedded associated
primes of modules and rings, and the definitions for Artinian rings and modules.
-/

@[expose] public section

universe u

open IsLocalRing

namespace IsLocalRing

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

end IsLocalRing
