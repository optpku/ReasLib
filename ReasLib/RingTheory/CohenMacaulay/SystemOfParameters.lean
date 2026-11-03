/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.CohenMacaulay.Module
public import ReasLib.RingTheory.RegularLocalRing.Parameters

@[expose] public section

open IsLocalRing RingTheory.Sequence

universe u

namespace Module.CohenMacaulay

variable {R : Type u} [CommRing R] [IsLocalRing R]

end Module.CohenMacaulay
