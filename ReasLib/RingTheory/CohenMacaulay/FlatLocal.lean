/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.CohenMacaulay.Module.RegularSequence
public import ReasLib.RingTheory.KrullDimension.Integral
public import ReasLib.RingTheory.Sequence.Regularity.BaseChange

/-!
# Cohen--Macaulayness under flat local base change

The API is organized around the local algebra-map owner `RingHom.Flat`.
Finite flatness gives the dimension-preserving special case, while the
dimension inequality criterion is independent of finite generation.
-/

@[expose] public section

universe u v

namespace RingHom.Flat

variable {R : Type u} {S : Type v}
variable [CommRing R] [CommRing S] [Algebra R S]
variable [IsLocalRing R] [IsLocalRing S]
variable [IsLocalHom (algebraMap R S)]

variable [IsNoetherianRing R] [IsNoetherianRing S]

end RingHom.Flat
