/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import Mathlib.Tactic.CrossRefAttribute
public import Mathlib.RingTheory.Localization.Away.Basic
public import ReasLib.RingTheory.RingHom.QuotientLift.StandardSmooth

@[expose] public section

/-!
# Standard-smooth quotient-lift covers

Smooth algebras admit standard-open covers whose charts have standard-smooth
lifts. Both quotient-map and arbitrary-surjection interfaces are provided.

@stack 04B1
-/

universe u v w

namespace Algebra.Smooth.QuotientLift

variable {R : Type u} {Sbar : Type v} [CommRing R] {I : Ideal R}
variable [CommRing Sbar] [Algebra (R ⧸ I) Sbar]

end Algebra.Smooth.QuotientLift
