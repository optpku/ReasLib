/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Alteration.RegularSource
public import ReasLib.RingTheory.AdicCompletion.AtPrime
public import ReasLib.RingTheory.Normal.Local
public import ReasLib.RingTheory.Normal.Nagata
public import ReasLib.RingTheory.Regular.JRing
public import ReasLib.RingTheory.RingHom.Fiber.Map

/-!
# Local algebra for alterations with regular source

This module re-exports the setup for alterations with regular source together
with completed local rings at prime ideals, normal local rings, and Nagata
finiteness conditions. The exports also include the J-ring conditions on
regular loci and the fibers of ring homomorphisms over residue fields.
-/

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.IsAlteration

variable (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [IsDomain A]
variable (X : Scheme.{u}) [IsIntegral X]
variable (π : X ⟶ Spec (.of A)) [IsAlteration π] [Scheme.Regular X]

include X π

end AlgebraicGeometry.IsAlteration
