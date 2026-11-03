/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.KrullDimension.Regular
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.CohenMacaulay.Module
public import ReasLib.RingTheory.Depth.RegularSequence

@[expose] public section

/-!
# Regular Sequences in Cohen--Macaulay Local Rings

The expected-codimension criterion below is independent of presentations and
belongs with the local Cohen--Macaulay self-module condition.

@stack 02JN
-/

universe u v

namespace Module.CohenMacaulay

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
variable [Module.CohenMacaulay R R]

end Module.CohenMacaulay

namespace RingTheory.Sequence.IsRegular

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
variable [Module.CohenMacaulay R R]

end RingTheory.Sequence.IsRegular

namespace Module.CohenMacaulay

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

end Module.CohenMacaulay
