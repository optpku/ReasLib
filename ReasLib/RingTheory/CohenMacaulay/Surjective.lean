/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.CohenMacaulay.Module
public import ReasLib.RingTheory.Depth.Surjective
public import ReasLib.RingTheory.KrullDimension.Module.Surjective

/-!
# Cohen-Macaulay Modules under Surjective Scalar Maps

@stack 0AAD

Surjective scalar restriction preserves both support dimension and local depth,
so the Cohen-Macaulay condition may be transported in either direction.
-/

@[expose] public section

universe u v w

namespace Module

namespace CohenMacaulay

variable {R : Type u} {S : Type v} {N : Type w}
variable [CommRing R] [CommRing S] [Algebra R S]
variable [IsLocalRing R] [IsLocalRing S]
variable [IsNoetherianRing R] [IsNoetherianRing S]
variable [AddCommGroup N] [Module S N] [Module R N] [IsScalarTower R S N]

end CohenMacaulay

end Module
