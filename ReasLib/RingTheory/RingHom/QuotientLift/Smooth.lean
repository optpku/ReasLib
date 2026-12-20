/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

import Mathlib.Tactic.CrossRefAttribute
public import Mathlib.RingTheory.Smooth.Basic
public import ReasLib.RingTheory.RingHom.QuotientLift.Syntomic

@[expose] public section

/-!
# Smooth quotient lifts

This file adds smoothness to quotient lifts and exposes the canonical
forgetful map to syntomic quotient lifts.
-/

universe u v w x

namespace RingHom.QuotientLift

variable {R : Type u} {R₀ : Type v} [CommRing R] [CommRing R₀]

/-- A quotient lift whose upstairs algebra is smooth. -/
@[stacks 07M8 "smooth quotient lift datum"]
structure Smooth (q : R →+* R₀) (A₀ : Type w)
    [CommRing A₀] [Algebra R₀ A₀]
    extends toQuotientLift : RingHom.QuotientLift.{u, v, w, x} q A₀ where
  /-- Smoothness of the upstairs algebra. -/
  [smooth : Algebra.Smooth R upstairs]

attribute [instance] Smooth.smooth

namespace Smooth

variable {q : R →+* R₀} {A₀ : Type w} [CommRing A₀] [Algebra R₀ A₀]

/-- Attach smoothness to an existing quotient lift. -/
def of (L : RingHom.QuotientLift q A₀)
    [Algebra.Smooth R L.upstairs] : Smooth q A₀ :=
  { toQuotientLift := L
    smooth := inferInstanceAs (Algebra.Smooth R L.upstairs) }

end Smooth

end RingHom.QuotientLift

namespace Algebra.Smooth

variable {R : Type u} {Sbar : Type v} [CommRing R] {I : Ideal R}
variable [CommRing Sbar] [Algebra (R ⧸ I) Sbar]

end Algebra.Smooth
