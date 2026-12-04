/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.CohenMacaulay.Module

/-!
# Depth and the Cohen-Macaulay condition for modules

This module re-exports the Cohen-Macaulay conditions for finite modules over
Noetherian rings. Over a local ring, the condition equates depth with the
Krull dimension of the support. Over a general Noetherian ring, the local
condition is imposed at every prime.
-/

@[expose] public section

universe u v

namespace Module.CohenMacaulay

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
variable {M : Type v} [AddCommGroup M] [Module R M] [Module.CohenMacaulay R M]

end Module.CohenMacaulay
