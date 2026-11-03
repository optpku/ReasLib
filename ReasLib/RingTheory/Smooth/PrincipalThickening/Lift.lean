/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.RingHom.Smooth
public import ReasLib.Algebra.Module.Torsion.Stability
public import ReasLib.RingTheory.Algebra.Quotient.PrincipalPower
public import ReasLib.RingTheory.Smooth.AtPrime.Map

/-!
# Lifting a smooth locus from a principal square thickening

This is the reusable principal-thickening form of Elkik's lifting step.  The
diagram is expressed through the canonical `PrincipalQuotient` maps, and the
localization condition is map-first, so no localized algebra instance is
required from callers.
-/

@[expose] public section

universe u v w x

open PrimeSpectrum
open scoped PrincipalIdeal

namespace Algebra.PrincipalThickening

variable {R : Type u} {Λ : Type v} {Cbar : Type w}
variable [CommRing R] [CommRing Λ] [CommRing Cbar] [Algebra R Λ]

namespace Lift

variable {π : R} [Algebra (R ⧸ principalPowerIdeal π 2) Cbar]
variable {toTargetSquare :
  Cbar →ₐ[R ⧸ principalPowerIdeal π 2] PrincipalQuotient R Λ π 2}

end Lift

end Algebra.PrincipalThickening
