/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Data.List.TFAE
public import ReasLib.RingTheory.CohenMacaulay.Module.Local
public import ReasLib.RingTheory.Henselian.Henselization.Depth
public import ReasLib.RingTheory.Henselian.Henselization.KrullDimension
public import ReasLib.RingTheory.Henselian.Noetherian
import Mathlib.Tactic.CrossRefAttribute

/-!
# Cohen-Macaulay local rings and henselization

The Cohen-Macaulay property of a Noetherian local ring is invariant under
henselization and strict henselization.

@stack 06LM
-/

@[expose] public section

universe u v w

namespace IsHenselizationOf

variable {R : Type u} {Rh : Type v} {Rsh : Type w}
variable [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
variable [CommRing Rh] [Algebra R Rh] [IsHenselizationOf R Rh]
variable [CommRing Rsh] [Algebra R Rsh] [IsStrictHenselizationOf R Rsh]

end IsHenselizationOf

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
