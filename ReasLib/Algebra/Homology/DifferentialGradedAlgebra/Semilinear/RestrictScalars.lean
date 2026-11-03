/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedAlgebra.RestrictScalars

/-!
# Restricting the base of semilinear chain-DGA morphisms

A semilinear morphism along `sigma : R →+* S` becomes linear over a common base ring `Q`
whenever the two structural maps from `Q` form a commutative triangle with `sigma`.  Both source
and target are restricted directly to `Q`; no iterated scalar restriction is exposed.
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe uQ uR uS uA

namespace ChainDGAlgebra.SemilinearHom

variable {Q : Type uQ} {R : Type uR} {S : Type uS}
variable [CommRing Q] [CommRing R] [CommRing S]
variable {rho : Q →+* R} {tau : Q →+* S} {sigma : R →+* S}
-- The semilinear owner itself allows different carrier universes.  This bundled-hom bridge uses
-- one carrier universe because `ChainDGAlgebra.Hom` currently does so.
variable {A : ChainDGAlgebra.{uR, uA} R} {B : ChainDGAlgebra.{uS, uA} S}

end ChainDGAlgebra.SemilinearHom
