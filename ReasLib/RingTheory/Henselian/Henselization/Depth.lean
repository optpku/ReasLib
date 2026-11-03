/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Flat.Fiber.Depth
public import ReasLib.RingTheory.Henselian.FaithfullyFlat
public import ReasLib.RingTheory.Henselian.Noetherian
import Mathlib.Tactic.CrossRefAttribute

/-!
# Depth and henselization

Henselization and strict henselization preserve the depth of a Noetherian
local ring.

@stack 06LL
-/

@[expose] public section

universe u v

namespace IsHenselizationOf

variable {R : Type u} {S : Type v}
variable [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
variable [CommRing S] [Algebra R S] [IsHenselizationOf R S]

end IsHenselizationOf

namespace IsStrictHenselizationOf

variable {R : Type u} {S : Type v}
variable [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
variable [CommRing S] [Algebra R S] [IsStrictHenselizationOf R S]

end IsStrictHenselizationOf
