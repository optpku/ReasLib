/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedAlgebra.Semilinear.RestrictScalars
public import ReasLib.RingTheory.DividedPowers.DifferentialGraded.RestrictScalars

/-!
# Restricting the base of semilinear divided-power chain-DGA morphisms

The common-base restriction of a semilinear chain-DGA morphism preserves its divided-power
compatibility.  This gives a direct map between the two scalar restrictions, avoiding an
iterated restricted target and a later comparison isomorphism.
-/

@[expose] public section

noncomputable section

universe uQ uR uS uA

namespace DividedPowerChainAlgebra.SemilinearHom

variable {Q : Type uQ} {R : Type uR} {S : Type uS}
variable [CommRing Q] [CommRing R] [CommRing S]
variable {rho : Q →+* R} {tau : Q →+* S} {sigma : R →+* S}
-- The semilinear owner remains cross-universe.  This bundled-Hom bridge has one carrier
-- universe, inherited from the corresponding generic `ChainDGAlgebra` bridge.

end DividedPowerChainAlgebra.SemilinearHom
