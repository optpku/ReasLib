/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import ReasLib.RingTheory.RingHom.SquareZero

@[expose] public section

/-!
# Closed points of square-zero extensions

A square-zero extension of a local ring has a canonical closed point on its
target, obtained by mapping the source maximal ideal.  Working with this ideal
directly avoids installing a theorem-produced local-ring instance merely to
form the induced map on residue fields.

-/

universe u v w

namespace RingHom.IsSquareZeroExtension

/-- The closed point on the target of a square-zero extension from a local
ring. -/
abbrev targetMaximalIdeal {A' : Type u} {A : Type v} [CommRing A'] [CommRing A]
    [IsLocalRing A'] (π : A' →+* A) [π.IsSquareZeroExtension] : Ideal A :=
  Ideal.map π (IsLocalRing.maximalIdeal A')

/-- A map from a local ring to the target of a square-zero extension carries
the closed point to the target closed point. -/
def IsLocalAtClosedPoint {A' : Type u} {A : Type v} {S : Type w}
    [CommRing A'] [CommRing A] [CommRing S] [IsLocalRing A'] [IsLocalRing S]
    (π : A' →+* A) [π.IsSquareZeroExtension] (g : S →+* A) : Prop :=
  IsLocalRing.maximalIdeal S = (targetMaximalIdeal π).comap g

end RingHom.IsSquareZeroExtension
