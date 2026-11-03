/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Ideal.UFD
public import ReasLib.RingTheory.Ideal.AssociatedPrime.Embedded

@[expose] public section

universe u

namespace Ideal

variable {R : Type u} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
variable [IsNoetherianRing R]

end Ideal
