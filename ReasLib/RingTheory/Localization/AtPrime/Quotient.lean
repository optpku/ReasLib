/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import ReasLib.RingTheory.Algebra.Quotient.BaseIdeal
public import ReasLib.RingTheory.Localization.Ideal
public import ReasLib.RingTheory.Localization.AtPrime.Map
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Quotients of prime-complement localizations

This leaf owns the map obtained by localizing an algebra homomorphism at a prime-complement and
then quotienting by the extension of an ideal of the base ring.  The construction is independent
of any chapter-specific notation; the underlying localization map remains
`AlgHom.Localization.AtPrime.map`, and the quotient map is the generic
`AlgHom.BaseIdeal.quotientMap` specialization.
-/

@[expose] public section

universe u v w

namespace AlgHom.Localization.AtPrime

variable {R : Type u} {A : Type v} {B : Type w}
variable [CommRing R] [CommRing A] [CommRing B]
variable [Algebra R A] [Algebra R B]

end AlgHom.Localization.AtPrime
