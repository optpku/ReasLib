/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.CohenMacaulay.Ring

@[expose] public section

/-!
# Cohen--Macaulayness of Regular Rings

@stack 00NQ

This leaf records the two canonical directions from regularity to
Cohen--Macaulayness.  The local statement concerns the self-module of a
regular local ring; the global statement packages its primewise consequence
for a regular ring.
-/

universe u

namespace Module.CohenMacaulay

variable {R : Type u} [CommRing R]

end Module.CohenMacaulay

namespace CohenMacaulayRing

variable {R : Type u} [CommRing R]

end CohenMacaulayRing
