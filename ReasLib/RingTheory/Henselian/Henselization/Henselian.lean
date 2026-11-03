/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.Henselian.Finite
public import ReasLib.RingTheory.Henselian.Henselization

@[expose] public section

/-!
# Henselizations over Henselian Bases

This leaf records the reusable rigidity of a henselization when its base is
already henselian.  It intentionally exposes only proposition-valued
consequences, rather than choosing an inverse to the structural map.
-/

universe u v

namespace IsHenselizationOf

variable {R : Type u} [CommRing R] [HenselianLocalRing R]
variable {S : Type v} [CommRing S] [Algebra R S] [IsHenselizationOf R S]

end IsHenselizationOf
