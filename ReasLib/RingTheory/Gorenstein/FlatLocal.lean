/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Gorenstein.Local
public import ReasLib.RingTheory.RingHom.Fiber.Quotient

/-!
# Gorenstein local rings and fibers of flat local maps

This module re-exports the finite self-injective dimension definition of
Gorenstein local rings and quotient presentations of residue-field fibers.
For a flat local map from `A` to `B`, the closed fiber is the quotient of `B`
by the extension of the maximal ideal of `A`.
-/

@[expose] public section

universe u v

namespace IsGorensteinLocalRing

variable {A : Type u} {B : Type v} [CommRing A] [CommRing B]
variable [IsLocalRing A] [IsLocalRing B]
variable [IsNoetherianRing A] [IsNoetherianRing B]
variable [Algebra A B] [IsLocalHom (algebraMap A B)] [Module.Flat A B]

end IsGorensteinLocalRing
