/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.RingHom.QuotientLift.Basic
public import ReasLib.RingTheory.RingHom.Syntomic.Basic

@[expose] public section

/-!
# Syntomic quotient lifts

This file adds syntomicity to the neutral quotient-lift datum and states its
canonical existence API for quotient maps and arbitrary surjections.
-/

universe u v w x

namespace RingHom.QuotientLift

variable {R : Type u} {R₀ : Type v} [CommRing R] [CommRing R₀]

/-- A quotient lift whose upstairs algebra map is syntomic. -/
@[stacks 07M8 "syntomic quotient lift datum"]
structure Syntomic (q : R →+* R₀) (A₀ : Type w)
    [CommRing A₀] [Algebra R₀ A₀]
    extends toQuotientLift : RingHom.QuotientLift.{u, v, w, x} q A₀ where
  /-- The upstairs algebra map is syntomic. -/
  syntomic : (algebraMap R upstairs).Syntomic

namespace Syntomic

variable {q : R →+* R₀} {A₀ : Type w} [CommRing A₀] [Algebra R₀ A₀]

/-- Attach syntomicity to an existing quotient lift. -/
def of (L : RingHom.QuotientLift q A₀)
    (syntomic : (algebraMap R L.upstairs).Syntomic) :
    Syntomic q A₀ :=
  { toQuotientLift := L
    syntomic := syntomic }

end Syntomic

end RingHom.QuotientLift

namespace Algebra.Syntomic

variable {R : Type u} {A₀ : Type v} [CommRing R] {I : Ideal R}
variable [CommRing A₀] [Algebra (R ⧸ I) A₀]

end Algebra.Syntomic
