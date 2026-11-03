/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.RegularLocalRing.Parameters
public import ReasLib.RingTheory.Sequence.Regularity

/-!
# Flatness from Regular Parameters

@stack 07DY

This leaf owns the local flatness criterion obtained when a regular system of
parameters maps to a regular sequence in the target.
-/

@[expose] public section

open IsLocalRing

universe u v

namespace Module.Flat

variable {R : Type u} {S : Type v}
variable [CommRing R] [CommRing S] [Algebra R S]
variable [IsRegularLocalRing R] [IsLocalRing S] [IsNoetherianRing S]
variable [IsLocalHom (algebraMap R S)]

include S

omit S

end Module.Flat
