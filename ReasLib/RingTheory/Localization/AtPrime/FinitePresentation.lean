/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.FinitePresentation
public import Mathlib.RingTheory.Flat.Equalizer
public import Mathlib.RingTheory.Support
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.LinearAlgebra.QuotientByIdeal.Exact
public import ReasLib.LinearAlgebra.QuotientByIdeal.Flat
public import ReasLib.LinearAlgebra.QuotientByIdeal.Mapped
public import ReasLib.RingTheory.Ideal.Localization
public import ReasLib.RingTheory.Ideal.Nakayama
public import ReasLib.RingTheory.RingHom.FinitePresentation.Algebra
public import ReasLib.RingTheory.Localization.AtPrime.Kernel
public import ReasLib.RingTheory.Localization.AtPrime.Quotient

/-!
# Finite-Presentation Localization Criterion at a Prime

This leaf owns the quotient-and-flatness criterion that turns a bijective map
after prime-complement localization and quotienting by a base ideal into
vanishing of the localized kernel, and hence into an isomorphism on a
principal-open neighbourhood.  The primitive comparison map is
`AlgHom.Localization.AtPrime.quotientMap`; no chapter-local localization
notation occurs in the public API.
-/

@[expose] public section

universe u v w

namespace AlgHom.Localization.AtPrime

variable {R : Type u} {S : Type v} {S' : Type w}
variable [CommRing R] [CommRing S] [CommRing S']
variable [Algebra R S] [Algebra R S']

end AlgHom.Localization.AtPrime
