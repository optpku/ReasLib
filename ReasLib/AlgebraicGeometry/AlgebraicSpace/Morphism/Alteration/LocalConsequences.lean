/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Regular
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Alteration
public import ReasLib.RingTheory.AdicCompletion.AtPrime
public import ReasLib.RingTheory.Normal.Local
public import ReasLib.RingTheory.Normal.Nagata
public import ReasLib.RingTheory.RingHom.Fiber.Map

/-!
# Local ring-theoretic consequences of regular alterations

A local Noetherian domain admitting an algebraic-space alteration from a regular
integral source has a regular principal localization, finite normalization, normal
completions of that normalization, and a regular generic formal fibre.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry IsLocalRing

universe u

namespace AlgebraicGeometry.AlgebraicSpace.IsAlteration

variable (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [IsDomain A]
variable (X : AlgebraicSpace (Spec (.of A))) 
variable (f : X ⟶ specSpace A)  [IsRegular X]

end AlgebraicGeometry.AlgebraicSpace.IsAlteration
