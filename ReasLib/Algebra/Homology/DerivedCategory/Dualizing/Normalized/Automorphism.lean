/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.Dualizing.Normalized

/-!
# Scalar automorphisms of derived objects

For an object `ω` of the derived category of modules over a commutative ring
`A`, `scalarUnitsToAut` sends a unit of `A` to the automorphism of `ω`
given by multiplication by that unit. The construction maps scalar units to
units of the endomorphism ring and identifies those units with automorphisms.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace CategoryTheory.DerivedCategory

/-- The canonical monoid homomorphism from scalar units to automorphisms of a derived object. -/
def scalarUnitsToAut
    (A : Type u) [CommRing A]
    [MonoidalCategory (DerivedCategory (ModuleCat.{u} A))]
    (ω : DerivedCategory (ModuleCat.{u} A)) : Aˣ →* Aut ω :=
  (Aut.unitsEndEquivAut ω).toMonoidHom.comp
    (Units.map (algebraMap A (End ω)).toMonoidHom)

namespace IsNormalizedDualizingComplex

end IsNormalizedDualizingComplex

end CategoryTheory.DerivedCategory
