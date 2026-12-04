/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.Dualizing.Normalized.DualizingModule
public import ReasLib.RingTheory.Ideal.MinimalPrime.TopDimension

/-!
# Dualizing modules and top-dimensional minimal primes

This module re-exports the dualizing module of a normalized dualizing complex,
its cohomology in degree minus the Krull dimension of the ring. It also
exports the set of minimal primes whose quotient has the same Krull dimension
as the ring, the locus used to study the support of this module.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace CategoryTheory.DerivedCategory.IsNormalizedDualizingComplex

variable {A : Type u} [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
variable [MonoidalCategory (DerivedCategory (ModuleCat.{u} A))]
variable (H : MonoidalClosed (DerivedCategory (ModuleCat.{u} A)))
variable (ω : DerivedCategory (ModuleCat.{u} A)) (hω : ω.IsNormalizedDualizingComplex H)

end CategoryTheory.DerivedCategory.IsNormalizedDualizingComplex

end
