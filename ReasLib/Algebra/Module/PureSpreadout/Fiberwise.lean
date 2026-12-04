/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.PureSpreadout.AtPrime
public import ReasLib.LinearAlgebra.UniversallyInjective.Quotient
public import ReasLib.RingTheory.Module.Support.LinearMap

/-!
# Fiberwise criteria for pure module maps

This module re-exports the tools for localizing at primes and testing universal
injectivity by reduction modulo ideals, including the maximal ideal of a local ring.
It also re-exports the loci where a linear map is injective, surjective, or bijective
after localization or after base change to a prime's residue field.
-/

@[expose] public section

universe u v w x z

namespace LinearMap

variable {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B]
variable (S : Submonoid B) {N : Type w} [AddCommGroup N]
variable {M : Type x} [AddCommGroup M]

end LinearMap
