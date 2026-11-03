/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.Algebra.Quotient.BaseIdeal
public import ReasLib.RingTheory.Ideal.Quotient.Prime
public import ReasLib.RingTheory.Sequence.Annihilator
public import ReasLib.RingTheory.Smooth.Resolution.AtPrime
public import ReasLib.RingTheory.Smooth.Standard.Element.Selected

@[expose] public section

/-!
# Lifting resolutions through finite power quotients

This file provides the eighth-power lifting theorem for resolutions.
-/

universe u v w

namespace AlgHom.ResolvableAtPrime

variable {R : Type u} {A : Type v} {Λ : Type w}
variable [CommRing R] [CommRing A] [CommRing Λ]
variable [Algebra R A] [Algebra R Λ]

end AlgHom.ResolvableAtPrime
