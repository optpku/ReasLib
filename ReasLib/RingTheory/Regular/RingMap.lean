/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.RingTheory.RingHom.Flat
import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.FieldTheory.GeometricRegularity
public import ReasLib.RingTheory.RingHom.Fiber.Map

@[expose] public section

/-!
# Regular Ring Maps

This module owns regularity for an explicit homomorphism of commutative rings.  The
definition combines flatness with geometric regularity of every residue-field fiber.

@stack 07BZ
-/

namespace RingHom

universe u v

/-- A ring map `f : R →+* S` is regular when it is flat and every fiber
`κ(p) ⊗[R] S` is geometrically regular over the residue field `κ(p)`. -/
@[stacks 07BZ "regular ring map"]
class Regular {R : Type u} {S : Type v} [CommRing R] [CommRing S] (f : R →+* S) :
    Prop extends f.Flat where
  /-- The fiber over every prime of the source is geometrically regular over its residue field. -/
  isGeometricallyRegular_fiber (p : PrimeSpectrum R) :
    Algebra.IsGeometricallyRegular p.asIdeal.ResidueField (f.Fiber p.asIdeal)

attribute [instance] Regular.isGeometricallyRegular_fiber

namespace Regular

section

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] {f : R →+* S}

namespace Fiber

end Fiber

end

end Regular

end RingHom
