/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

import Mathlib.Tactic.CrossRefAttribute
public import Mathlib.RingTheory.Smooth.StandardSmoothCotangent
public import ReasLib.RingTheory.RingHom.QuotientLift.Smooth

@[expose] public section

/-!
# Standard-smooth quotient lifts

This file owns standard-smooth quotient lifts, their forgetful maps, and the
surjection-level lifting API used by standard-open covers.
-/

universe u v w x

namespace RingHom.QuotientLift

variable {R : Type u} {R₀ : Type v} [CommRing R] [CommRing R₀]

/-- A quotient lift whose upstairs algebra is standard smooth. -/
@[stacks 04B1 "standard-smooth quotient lift datum"]
structure StandardSmooth (q : R →+* R₀) (A₀ : Type w)
    [CommRing A₀] [Algebra R₀ A₀]
    extends toQuotientLift : RingHom.QuotientLift.{u, v, w, x} q A₀ where
  /-- Standard smoothness of the upstairs algebra. -/
  [standardSmooth : Algebra.IsStandardSmooth R upstairs]

attribute [instance] StandardSmooth.standardSmooth

namespace StandardSmooth

variable {q : R →+* R₀} {A₀ : Type w} [CommRing A₀] [Algebra R₀ A₀]

/-- Attach standard smoothness to an existing quotient lift. -/
def of (L : RingHom.QuotientLift q A₀)
    [Algebra.IsStandardSmooth R L.upstairs] : StandardSmooth q A₀ :=
  { toQuotientLift := L
    standardSmooth := inferInstanceAs (Algebra.IsStandardSmooth R L.upstairs) }

/-- Forget standard smoothness while retaining the induced smoothness and the
same quotient-lift data. -/
def toSmooth (L : StandardSmooth q A₀) : Smooth q A₀ :=
  { toQuotientLift := L.toQuotientLift
    smooth := inferInstanceAs (Algebra.Smooth R L.upstairs) }

end StandardSmooth

end RingHom.QuotientLift

namespace Algebra.IsStandardSmooth

variable {R : Type u} {T : Type v} [CommRing R] {I : Ideal R}
variable [CommRing T] [Algebra (R ⧸ I) T]

end Algebra.IsStandardSmooth
