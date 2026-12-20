/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.RingTheory.RingHom.SquareZero

/-!
# Quotient equivalence associated to a square-zero extension

For a square-zero surjection, quotienting the source by the annihilator of the kernel agrees with
quotienting the target by the descended annihilator.  The inverse map is constructed explicitly:
lift a target element to the source and then take its annihilator-quotient class.  Its public
specification makes the result independent of the selected lift.
-/

@[expose] public section

noncomputable section

universe u v

namespace RingHom.SquareZeroExtension

variable {R' : Type u} {R : Type v} [CommRing R'] [CommRing R]
variable (f : R' →+* R) [f.IsSquareZeroExtension]

/-- A selected source lift of a target element.  Public constructions use its specification, not
the selected representative itself. -/
def sourceLift (r : R) : R' :=
  Classical.choose (RingHom.IsSquareZeroExtension.surjective (f := f) r)

end RingHom.SquareZeroExtension
